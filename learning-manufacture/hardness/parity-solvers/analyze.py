"""Aggregate results.jsonl: median time/conflicts per (cfg,delta,n); fit
log2(median time) = a + b n  (exponential)  vs  log2(median time) = a + k log2 n (polynomial),
same for conflicts; R^2 for each.  Fit only points with median time >= 0.05 s (startup noise)."""
import json, statistics, math, collections
import numpy as np
rows = [json.loads(l) for l in open('results.jsonl')]
g = collections.defaultdict(list)
for r in rows: g[(r['cfg'], r['delta'], r['n'])].append(r)
def fit(xs, ys):
    A = np.vstack([np.ones(len(xs)), xs]).T
    coef, *_ = np.linalg.lstsq(A, ys, rcond=None)
    pred = A @ coef; ss = ((ys - pred) ** 2).sum(); st = ((ys - ys.mean()) ** 2).sum()
    return coef[1], 1 - ss / st if st > 0 else float('nan')
print('| cfg | Δ | n | answers | median time (s) | median conflicts |')
print('|---|---|---|---|---|---|')
fits = []
for cfg in ['cms_plain', 'cadical', 'cms_gj_xor', 'cms_gj_cnf']:
    for delta in sorted({k[1] for k in g}):
        pts = sorted(k[2] for k in g if k[0] == cfg and k[1] == delta)
        if not pts: continue
        X, T, C = [], [], []
        for n in pts:
            rs = g[(cfg, delta, n)]
            ans = collections.Counter(r['answer'] for r in rs)
            mt = statistics.median(r['time'] if r['answer'] != 'TIMEOUT' else float('inf') for r in rs)
            cs = [r['conflicts'] for r in rs if r.get('conflicts') is not None]
            mc = statistics.median(cs) if cs else None
            print(f"| {cfg} | {delta} | {n} | {dict(ans)} | {mt:.3g} | {mc} |")
            if mt != float('inf') and mt >= 0.05 and ans.get('TIMEOUT', 0) == 0:
                X.append(n); T.append(math.log2(mt)); C.append(math.log2(mc) if mc else None)
        if len(X) >= 3:
            X = np.array(X, float); T = np.array(T)
            be, re_ = fit(X, T); kp, rp = fit(np.log2(X), T)
            cc = [c for c in C if c is not None]
            if len(cc) == len(X):
                Cc = np.array(cc); bce, rce = fit(X, Cc); kcp, rcp = fit(np.log2(X), Cc)
            else: bce = rce = kcp = rcp = float('nan')
            fits.append((cfg, delta, int(X[0]), int(X[-1]), be, re_, kp, rp, bce, rce, kcp, rcp))
print()
print('| cfg | Δ | n range | time: 2^{b n}, b | R² exp | time: n^k, k | R² poly | confl: b | R² exp | confl: k | R² poly |')
print('|---|---|---|---|---|---|---|---|---|---|---|')
for f in fits:
    print(f"| {f[0]} | {f[1]} | {f[2]}–{f[3]} | {f[4]:.4f} | {f[5]:.3f} | {f[6]:.2f} | {f[7]:.3f} | {f[8]:.4f} | {f[9]:.3f} | {f[10]:.2f} | {f[11]:.3f} |")
