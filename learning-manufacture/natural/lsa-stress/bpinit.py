"""c=3 check: does BP from random initial messages (or SP from random nostar inits) reach the planted fixed point (AUC=1)?"""
import sys, numpy as np, json
from multiprocessing import Pool
from common import Inst, auc
from sp import Solver
def one(a):
    n, c, seed = a
    I = Inst(n, c, seed); S = Solver(I); S.reset(); rng = np.random.default_rng(seed)
    hits = 0; best = 0
    for t in range(30):
        r0 = np.exp(rng.normal(0, 3, 3 * I.m))
        _, lm = S.bp(r=r0, iters=2000); a1 = auc(lm, I.isP)
        eta, Wp, Wm, W0 = S.sp(rng=rng, nostar=True, iters=2000); a2 = auc(Wp, I.isP)
        best = max(best, a1, a2); hits += (a1 > 0.999) or (a2 > 0.999)
    return dict(n=n, c=c, seed=seed, hits_of_30=int(hits), best=best)
if __name__ == "__main__":
    jobs = [(n, 3.0, 4242000 + n * 7 + i) for n in [300, 800] for i in range(12)]
    with Pool(2) as p:
        for o in p.imap_unordered(one, jobs): print(json.dumps(o), flush=True)
