"""T3: temporal competition Delta-scan (lesson A fires, lesson B arrives Delta later) across boxes.
Edges located by event-exact simulation + bisection."""
import sys, math, json, numpy as np
from multiprocessing import Pool
from pcell import nominal, perturb, Cell
from t1_ana import sample
P0 = nominal(); TOL = 1e-6

def run(P, dl, gA=None, Bports=(0, 2), b0=None, Aport=1):
    z = [math.log(P['g0'][i]) for i in range(3)]
    z[Aport] = math.log(P['C'][Aport]) if gA is None else math.log(gA)
    c = Cell(P, list(z), b=b0)
    c.deliver(Aport, 1.0)
    for i in Bports: c.deliver(i, 1.0 + dl)
    ok = c.quiesce()
    fz = [ (c.z[i]-z[i]) / (P['kz']*(P['m_error'][i]-P['m_ready'][i])) for i in Bports]
    fb = [ c.y[9+i] / (P['kb']*(P['m_mark'][i]-P['m_silent'][i])) for i in Bports]
    return dict(nf=len(c.fires), fz=fz, fb=fb, dzA=c.z[Aport]-z[Aport], dbA=c.y[9+Aport], ok=ok, minE=c.minE, F=c.fires[0]-1 if c.fires else None)

def cls(r):
    vals = r['fz'] + r['fb']
    if any(TOL < v < 1 - TOL for v in vals) or abs(r['dzA']) > 1e-9 or abs(r['dbA']) > 1e-9: return 'partial'
    if len(set(round(v) for v in r['fz'])) > 1 or len(set(round(v) for v in r['fb'])) > 1: return 'mixed'
    z, b = round(r['fz'][0]), round(r['fb'][0])
    if r['nf'] != 1: return f'nf{r["nf"]}'
    return {(0, 0): 'merged', (0, 1): 'blocked', (1, 1): 'leak', (1, 0): 'free'}[(z, b)]

def bisect(P, lo, hi, pred, kw, tol=1e-4):
    # pred(lo)=True, pred(hi)=False
    while hi - lo > tol:
        mid = (lo + hi) / 2
        if pred(cls(run(P, mid, **kw))): lo = mid
        else: hi = mid
    return lo, hi

def scan(args):
    eps, kw = args
    P = perturb(P0, eps)
    b0 = kw.get('b0') or P['b0']
    R0 = 1 + math.log(P['q_fast']/P['q_reopen'])/b0 + 1.0
    grid = list(np.arange(0.0, 0.4, 0.02)) + list(np.arange(0.4, R0 + 1.5, 0.25))
    seq = []; anomalies = []
    for d in grid:
        c = cls(run(P, d, **kw)); seq.append((float(d), c))
    # compress
    comp = []
    for d, c in seq:
        if not comp or comp[-1][1] != c: comp.append([d, c])
    whole = [c for _, c in comp if c != 'partial']
    order_ok = whole == ['merged', 'blocked', 'leak', 'free']
    edges = {}
    if order_ok:
        names = ['merged', 'blocked', 'leak', 'free']
        for a_, b_ in zip(names, names[1:]):
            la = max(d for d, c in seq if c == a_ and d < min(dd for dd, cc in seq if cc == b_))
            fb_ = min(d for d, c in seq if c == b_ and d > la)
            lo, _ = bisect(P, la, fb_, lambda c: c == a_, kw)
            _, hi = bisect(P, la, fb_, lambda c: c != b_, kw)
            edges[f'{a_}/{b_}'] = (lo, hi)
    return dict(comp=comp, order_ok=order_ok, edges=edges)

if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == 'nominal':
        cases = [('reference: A g=4 port1, B={0,2}', {}),
                 ('A g=3.98 (k=2)', dict(gA=1.2*math.exp(1.2))), ('A g=2.19 (k=1)', dict(gA=1.2*math.exp(0.6))),
                 ('A g=1.8149 (port1 at weakest firing single)', dict(gA=0.3*math.exp(1.8))),
                 ('B={0} only', dict(Bports=(0,))), ('b0=0.07', dict(b0=0.07)), ('b0=0.10', dict(b0=0.10))]
        with Pool(3) as pool: res = pool.map(scan, [({}, kw) for _, kw in cases])
        out = []
        for (name, kw), r in zip(cases, res):
            print(name, "| order ok:", r['order_ok'], "| edges:", {k: (round(v[0], 4), round(v[1], 4), round(v[1]-v[0], 4)) for k, v in r['edges'].items()})
            out.append(dict(name=name, **r))
        json.dump(out, open('t3_nominal.json', 'w'), indent=1)
    else:
        eps = float(mode); nr = int(sys.argv[2]); nv = int(sys.argv[3])
        pts = [{}] + sample(eps, nr, 31) + sample(eps, nv, 32, vertex=True)
        with Pool(3) as pool: res = pool.map(scan, [(e, {}) for e in pts], chunksize=2)
        ok = sum(r['order_ok'] for r in res)
        print(f"box ±{eps*100}%: {len(res)} points, regime order merged/blocked/leak/free intact at {ok}")
        bad = [r['comp'] for r in res if not r['order_ok']]
        for b in bad[:5]: print("  non-standard sequence:", b)
        summ = {}
        for k in ['merged/blocked', 'blocked/leak', 'leak/free']:
            E = np.array([r['edges'][k] for r in res if r['order_ok']])
            if len(E) == 0: continue
            summ[k] = dict(lo_min=E[:, 0].min(), lo_max=E[:, 0].max(), hi_min=E[:, 1].min(), hi_max=E[:, 1].max(),
                           width_min=(E[:, 1]-E[:, 0]).min(), width_max=(E[:, 1]-E[:, 0]).max(), nominal=res[0]['edges'].get(k))
            print(f"  {k}: window lo in [{summ[k]['lo_min']:.4f},{summ[k]['lo_max']:.4f}], hi in [{summ[k]['hi_min']:.4f},{summ[k]['hi_max']:.4f}], width [{summ[k]['width_min']:.4f},{summ[k]['width_max']:.4f}]; nominal {summ[k]['nominal']}")
        if 'merged/blocked' in summ and 'blocked/leak' in summ:
            print(f"  sampled-safe 'blocked' Delta range: ({summ['merged/blocked']['hi_max']:.4f}, {summ['blocked/leak']['lo_min']:.4f})")
        json.dump(dict(summary=summ, n=len(res), ok=ok, results=res, eps=[{f"{k[0]}{'' if k[1] is None else k[1]}": v for k, v in e.items()} for e in pts]), open(f't3_{mode}.json', 'w'), default=float)
