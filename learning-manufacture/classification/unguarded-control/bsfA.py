"""Exp A: BSF (bsf.py law) with depression off (q- = 0): sigma=0 patterns never change J; sigma=1 patterns
potentiate their active synapses iff h <= K1 (margin-gated stop-learning), q+ = 1.
Patterns are re-indexed in lexicographic order of their active sets before planting (published sorted).
Encoding = satenc_nodep.py: bsf-comparison/satenc.py with dn_t := false (depression disabled), nothing else changed.
Usage: bsfA.py OUT P_list reps budget tlim workers [allpos]"""
import sys, json, time, numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'bsf-comparison'))
from threading import Timer
from bsf import Instance
from satenc_nodep import encode
from pysat.solvers import Solver
from multiprocessing import Pool
M, TH, DL, LAM = 10, 5.0, 1.0, 4

class NoDep(Instance):
    def step(self, J, mu, t):
        S = self.S[mu]
        if self.sigma[mu] == 1 and int(J[S].sum()) <= self.K1:
            J[S] = np.maximum(J[S], self.R[t, S]); return True
        return False

def make(N, k, allpos=False, dep=False):
    seed = int(1_000_000 + N*1000 + int(LAM*10)*20 + k)   # exp3.py seed formula
    P = int(round(LAM*N/M))
    inst = (Instance if dep else NoDep)(N, P, M, TH, DL, q=1.0, epochs=1, seed=seed)
    if allpos: inst.sigma[:] = 1
    perm = sorted(range(P), key=lambda mu: tuple(inst.S[mu]))
    inst.X = inst.X[perm]; inst.S = [inst.S[mu] for mu in perm]; inst.sigma = inst.sigma[perm]
    inst.plant(np.random.default_rng(seed + 3))
    return inst, seed

def probe(inst, m=100, rs=0):
    rng = np.random.default_rng(rs); same = 0; seen = set()
    for _ in range(m):
        Jf = inst.run(rng.permutation(inst.P)); same += bool((Jf == inst.Jf).all()); seen.add(Jf.tobytes())
    return same/m, len(seen)

def job(a):
    N, k, budget, tlim, allpos = a
    inst, seed = make(N, k, allpos)
    pr = probe(inst, 100, seed)
    instd, _ = make(N, k, allpos, dep=True); prd = probe(instd, 100, seed)
    t0 = time.time()
    cl, x, pool = encode(inst)
    s = Solver(name='cadical195', bootstrap_with=cl); s.conf_budget(budget)
    tm = Timer(tlim, lambda: s.interrupt()); tm.start()
    r = s.solve_limited(expect_interrupt=True); tm.cancel()
    conf = s.accum_stats().get('conflicts', -1); ok = None; same = None
    if r:
        ms = set(l for l in s.get_model() if l > 0)
        seq = [next(mu for mu in range(inst.P) if x[mu, t] in ms) for t in range(inst.P)]
        ok = bool((inst.run(seq) == inst.Jf).all()); same = seq == list(inst.true_order)
    s.delete()
    nwrite = sum(1 for mu in range(inst.P) if inst.sigma[mu] == 1)
    return dict(N=N, P=inst.P, k=k, seed=seed, allpos=allpos, res=r, conflicts=conf, budget=budget,
                time=round(time.time()-t0, 1), verified=ok, same_as_true=same, ncl=len(cl), npos=nwrite,
                probe_same=pr[0], probe_distinct=pr[1], probe_same_dep=prd[0], probe_distinct_dep=prd[1])

if __name__ == '__main__':
    out = sys.argv[1]; Ps = [int(x) for x in sys.argv[2].split(',')]
    reps, budget, tlim, nw = int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5]), int(sys.argv[6])
    allpos = len(sys.argv) > 7 and sys.argv[7] == 'allpos'
    alive = True
    with Pool(nw) as p, open(out, 'a') as f:
        for P in Ps:
            N = P*M//LAM
            rs = []
            for r in p.imap_unordered(job, [(N, k, budget, tlim, allpos) for k in range(reps)]):
                print(json.dumps(r), file=f, flush=True); rs.append(r)
            print('done P', P, flush=True)
            if 2*sum(1 for r in rs if r['res'] is not True) >= len(rs): print('stop', P); break
