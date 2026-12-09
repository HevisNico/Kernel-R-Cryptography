# Fits of log(median conflicts) vs n (exponential) and vs log n (polynomial), per (d, family, solver). Dedupes by key.
import json, sys, numpy as np, collections
recs = {}
for l in open(sys.argv[1]):
    r = json.loads(l); recs[(r['n'], r['d'], r['fam'], r['seed'])] = r
nmin = int(sys.argv[2]) if len(sys.argv) > 2 else 0
cells = collections.defaultdict(list)
for r in recs.values():
    if not r.get('exact_cover'): cells[(r['d'], r['fam'])].append(r)
for (d, fam), rs in sorted(cells.items()):
    for s, key in (('cadical', 'conf'), ('minisat', 'conf'), ('cadical', 'drat_lemmas')):
        byn = collections.defaultdict(list)
        for r in rs:
            if s in r: byn[r['n']].append(r[s])
        pts = []
        for n in sorted(byn):
            if n < nmin: continue
            v = byn[n]; solved = [x for x in v if x['res'] is False]
            if len(solved) * 2 <= len(v): continue          # median censored by the cap: skip
            vals = [x.get(key, 10**9) if x['res'] is False else 10**9 for x in v]
            pts.append((n, np.median(vals)))
        if len(pts) < 3: continue
        n = np.array([p[0] for p in pts], float); y = np.log(np.array([p[1] for p in pts], float))
        A = np.vstack([n, np.ones_like(n)]).T; ce, se, *_ = np.linalg.lstsq(A, y, rcond=None); sse_e = float(np.sum((A @ ce - y) ** 2))
        B = np.vstack([np.log(n), np.ones_like(n)]).T; cp, sp, *_ = np.linalg.lstsq(B, y, rcond=None); sse_p = float(np.sum((B @ cp - y) ** 2))
        print(f"d={d} {fam:5s} {s:7s} {key:11s} n={int(n[0])}..{int(n[-1])} ({len(n)} pts): exp rate {ce[0]:.4f}/port (x{np.exp(15*ce[0]):.2f} per +15) SSE={sse_e:.3f} | "
              f"poly degree {cp[0]:.2f} SSE={sse_p:.3f} | winner: {'EXP' if sse_e < sse_p else 'POLY'} (ratio {sse_p/max(sse_e,1e-9):.1f})")
