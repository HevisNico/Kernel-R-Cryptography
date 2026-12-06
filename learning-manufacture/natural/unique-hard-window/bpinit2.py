"""Random-init BP attack (as natural/lsa-stress/bpinit.py, BP part only): 30 random initial message sets per key,
BP up to 2000 iterations; a hit = the top-|W|/3 marginals form an exact cover of W (verified) -- reported whether = P."""
import sys, os, json, time, numpy as np
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import Inst, auc, check
from sp import Solver
from cell import seed_of
def one(a):
    n, c, i, T = a
    seed = seed_of(n, c, i); I = Inst(n, c, seed); S = Solver(I); S.reset(); rng = np.random.default_rng(seed + 99)
    Pidx = frozenset(np.where(I.isP)[0].tolist()); hits = 0; other = 0; best = 0; t0 = time.time()
    for t in range(T):
        r0 = np.exp(rng.normal(0, 3, 3 * I.m))
        _, lm = S.bp(r=r0, iters=2000); best = max(best, auc(lm, I.isP))
        top = frozenset(np.argsort(-lm)[:I.w // 3].tolist())
        if check(I.les, I.w, top):
            if top == Pidx: hits += 1
            else: other += 1
    return dict(n=n, c=c, i=i, seed=seed, inits=T, hitsP=hits, hits_other=other, best_auc=best, time=round(time.time() - t0, 1))
if __name__ == '__main__':
    ns = [int(x) for x in sys.argv[1].split(',')]; cs = [float(x) for x in sys.argv[2].split(',')]
    i0, i1 = map(int, sys.argv[3].split(':')); outf = sys.argv[4]
    jobs = [(n, c, i, 30) for n in ns for c in cs for i in range(i0, i1)]
    with Pool(3) as p, open(outf, 'a') as f:
        for o in p.imap_unordered(one, jobs): f.write(json.dumps(o) + '\n'); f.flush(); print(o, flush=True)
