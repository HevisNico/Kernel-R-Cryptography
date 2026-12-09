# Third model: log(median conflicts) = a + b n^alpha, best alpha on a grid (alpha=1: exponential; alpha->0: polynomial).
import json, sys, numpy as np, collections
recs = {}
for l in open(sys.argv[1]):
    r = json.loads(l); recs[(r['n'], r['d'], r['fam'], r['seed'])] = r
cells = collections.defaultdict(list)
for r in recs.values():
    if not r.get('exact_cover'): cells[(r['d'], r['fam'])].append(r)
for (d, fam), rs in sorted(cells.items()):
    for s in ('cadical', 'minisat'):
        byn = collections.defaultdict(list)
        for r in rs:
            if s in r: byn[r['n']].append(r[s])
        pts = [(n, np.median([x['conf'] for x in v])) for n, v in sorted(byn.items()) if sum(x['res'] is False for x in v) * 2 > len(v)]
        n = np.array([p[0] for p in pts], float); y = np.log([p[1] for p in pts])
        best = None
        for al in np.arange(0.2, 1.81, 0.05):
            A = np.vstack([n ** al, np.ones_like(n)]).T; c, *_ = np.linalg.lstsq(A, y, rcond=None); sse = float(np.sum((A @ c - y) ** 2))
            if best is None or sse < best[0]: best = (sse, al, c[0])
        loc = [f"{int(n[i])}-{int(n[i+1])}:{(y[i+1]-y[i])/(n[i+1]-n[i]):.3f}/{(y[i+1]-y[i])/np.log(n[i+1]/n[i]):.1f}" for i in range(len(n)-1)]
        print(f"d={d} {fam:5s} {s:7s}: best alpha={best[1]:.2f} SSE={best[0]:.3f} | local exp-rate/poly-degree: {' '.join(loc)}")
