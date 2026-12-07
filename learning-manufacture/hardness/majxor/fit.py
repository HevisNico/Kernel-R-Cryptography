"""Fits: log2(median time) and log2(median conflicts) ~ b*n (exp) and ~ k*log2 n (poly), over points
with median time >= 0.05 s and no timeout; G&D: log2(median nodes) ~ b*n."""
import json, statistics, collections, numpy as np
def fit(xs, ys):
    A = np.vstack([xs, np.ones(len(xs))]).T; c, res, *_ = np.linalg.lstsq(A, ys, rcond=None)
    yhat = A @ c; r2 = 1 - ((ys - yhat) ** 2).sum() / max(((ys - ys.mean()) ** 2).sum(), 1e-12); return c[0], r2
pts = collections.defaultdict(list)
for l in open('results.jsonl'):
    x = json.loads(l); pts[(x['cfg'], x['r'], x['delta'], x['n'])].append(x)
print('| cfg | r | Δ | n | answers | median time (s) | median conflicts |\n|---|---|---|---|---|---|---|')
groups = collections.defaultdict(list)
for k in sorted(pts):
    rs = pts[k]; ans = collections.Counter(x['answer'] for x in rs)
    mt = statistics.median(x['time'] if x['answer'] != 'TIMEOUT' else float('inf') for x in rs)
    cf = [x['conflicts'] for x in rs if x['answer'] != 'TIMEOUT' and x['conflicts'] is not None]
    mc = statistics.median(cf) if cf else None
    print(f"| {k[0]} | {k[1]} | {k[2]} | {k[3]} | {dict(ans)} | {mt:.3g} | {mc} |")
    if 'TIMEOUT' not in ans and mt >= 0.05: groups[k[:3]].append((k[3], mt, mc))
print('\n| cfg | r | Δ | n range | time 2^{bn}: b | R² | time n^k: k | R² | confl b | R² |\n|---|---|---|---|---|---|---|---|---|---|')
for g in sorted(groups):
    v = sorted(groups[g])
    if len(v) < 3: continue
    n = np.array([a for a, _, _ in v], float); t = np.log2([b for _, b, _ in v]); c = np.log2([max(cc, 1) for _, _, cc in v])
    b, r2 = fit(n, t); k, r2p = fit(np.log2(n), t); bc, r2c = fit(n, c)
    print(f"| {g[0]} | {g[1]} | {g[2]} | {int(n[0])}–{int(n[-1])} | {b:.3f} | {r2:.3f} | {k:.2f} | {r2p:.3f} | {bc:.3f} | {r2c:.3f} |")
gp = collections.defaultdict(list)
try:
    for l in open('gd.jsonl'):
        x = json.loads(l); gp[(x['r'], x['delta'], x['n'])].append(x)
except FileNotFoundError: pass
print('\n| r | Δ | n | answers | median nodes |\n|---|---|---|---|---|')
gg = collections.defaultdict(list)
for k in sorted(gp):
    rs = gp[k]
    if len(rs) < 5: continue
    ans = collections.Counter(x['answer'] for x in rs); mn = statistics.median(x['nodes'] for x in rs)
    print(f"| {k[0]} | {k[1]} | {k[2]} | {dict(ans)} | {mn:.3g} |")
    if 'LIMIT' not in ans: gg[k[:2]].append((k[2], mn))
print('\n| r | Δ | n range | nodes 2^{bn}: b | R² |\n|---|---|---|---|---|')
for g in sorted(gg):
    v = sorted(gg[g]); v = [p for p in v if p[1] >= 100]
    if len(v) < 3: continue
    b, r2 = fit(np.array([a for a, _ in v], float), np.log2([c for _, c in v]))
    print(f"| {g[0]} | {g[1]} | {v[0][0]}–{v[-1][0]} | {b:.3f} | {r2:.3f} |")
