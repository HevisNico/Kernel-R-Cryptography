"""Validate exact greedy-probability formula against direct simulation of random orders (small n)."""
import sys, random, math, json, numpy as np
from collections import Counter
from b2lib import *
out = []
for (n, c, seed, M) in [(12,5.0,1,400000),(12,4.0,2,400000),(15,5.0,3,600000),(15,6.0,4,600000),(18,6.0,5,600000)]:
    rng, L, masks, order = make(n, c, seed)
    W, P = greedy(masks, order)
    covers, comp, _ = enumerate_covers(W, L, masks, n, 10**6, 60)
    lf, _, _ = weights(L, n, covers, 0)
    lis, se, ess = weights(L, n, covers, 1, 400, 1.0, 7)
    cnt = Counter(); idx = list(range(len(L))); r = random.Random(seed + 99)
    for _ in range(M):
        r.shuffle(idx); w2, p2 = greedy(masks, idx)
        if w2 == W: cnt[tuple(sorted(p2))] += 1
    tot_hits = sum(cnt.values())
    print(f"n={n} c={c} Z={len(covers)} hits={tot_hits}/{M}  sum_exact={np.exp(lf).sum()*M:.1f}")
    zs = []
    for cv, l, li in zip(covers, lf, lis):
        k = cnt[cv]; e = math.exp(l) * M
        z = (k - e) / math.sqrt(max(e, 1e-9))
        zs.append(z)
        print(f"   exact_exp={e:9.1f} observed={k:6d} z={z:+.2f}  IS/exact-1={math.exp(li-l)-1:+.4f}")
    chi2 = sum(z*z for z in zs)
    print(f"   chi2={chi2:.1f} on {len(zs)} cells; outputs not covers of W: {set(cnt)-set(covers)}")
    out.append(dict(n=n,c=c,seed=seed,M=M,Z=len(covers),hits=tot_hits,chi2=chi2,
                    exp_hits=float(np.exp(lf).sum()*M), max_IS_relerr=float(np.max(np.abs(np.exp(lis-lf)-1)))))
json.dump(out, open('validate_exact.json','w'), indent=1)
