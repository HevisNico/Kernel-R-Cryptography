"""Fit median conflicts vs size: exponential (log c = a + b n) vs power (log c = a + b log n). Censored runs count as
the budget (so a censored median is a lower bound)."""
import json, collections, sys, numpy as np, statistics as st
def load(path, keys, size):
    g = collections.defaultdict(lambda: collections.defaultdict(list))
    rows = {}
    for l in open(path):
        r = json.loads(l); rows[tuple(r[k] for k in keys) + (r[size], r.get('rep', r.get('k')))] = r  # dedupe reruns
    for r in rows.values():
        v = r['conflicts'] if r['res'] is True else max(r['conflicts'], r.get('budget', 0))
        g[tuple(r[k] for k in keys)][r[size]].append((v, r['res'] is True, r))
    return g
def fit(xs, ys):
    x = np.array(xs, float); y = np.log(np.maximum(np.array(ys, float), 1))
    out = {}
    for name, X in (('exp', x), ('pow', np.log(x))):
        b = np.polyfit(X, y, 1); pred = np.polyval(b, X)
        out[name] = (b[0], 1 - np.sum((y-pred)**2)/np.sum((y-y.mean())**2))
    return out
def table(path, keys, size, minsize=0):
    g = load(path, keys, size); lines = []
    for key in sorted(g):
        pts = []
        for s in sorted(g[key]):
            rs = g[key][s]; med = st.median(v for v, _, _ in rs); uns = sum(1 for _, ok, _ in rs if not ok)
            ver = all(r['verified'] for _, ok, r in rs if ok)
            pts.append((s, med, uns, len(rs), ver, max(v for v, _, _ in rs)))
        sel = [(s, m) for s, m, u, nn, _, _ in pts if s >= minsize and 2*u < nn]
        f = fit(*zip(*sel)) if len(sel) >= 3 else None
        lines.append((key, pts, f, len(sel)))
    return lines
if __name__ == '__main__':
    path, keys, size, mins = sys.argv[1], sys.argv[2].split(','), sys.argv[3], float(sys.argv[4]) if len(sys.argv) > 4 else 0
    for key, pts, f, m in table(path, keys, size, mins):
        print(dict(zip(keys, key)))
        for s, med, u, nn, ver, mx in pts: print(f'   {size}={s}: median {med:.0f}  max {mx:.0f}  unsolved {u}/{nn}  verified {ver}')
        sp=[(s_,m_) for s_,m_,u,nn,_,_ in pts if 2*u<nn and m_>0]
        loc=[f"{a[0]}->{b[0]}: {np.log(b[1]/a[1])/np.log(b[0]/a[0]):.1f}" for a,b in zip(sp,sp[1:]) if a[0]>=mins]
        print('   local log-log exponents:', ', '.join(loc))
        if f: print(f"   fit on {m} pts: exp slope {f['exp'][0]:.4f}/unit (x{np.exp(30*f['exp'][0]):.2f} per +30) R2={f['exp'][1]:.3f} | power exponent {f['pow'][0]:.2f} R2={f['pow'][1]:.3f}")
