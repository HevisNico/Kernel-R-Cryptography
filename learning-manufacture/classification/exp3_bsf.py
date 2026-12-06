"""Exp 3: BSF control scaled (rerun of bsf-comparison/exp3.py at lambda=4, M=10, theta=5, delta=1, q=1, 1 epoch).
Same instance seeds/encoding as exp3.py; adds a wall-clock timeout via solver interrupt and incremental jsonl output."""
import sys, os, json, time
from threading import Timer
import numpy as np
from multiprocessing import Pool
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'bsf-comparison'))
from bsf import Instance
from satenc import encode
from pysat.solvers import Solver
JOBS = [(180, [0, 1, 2]), (200, [0])]
M = 10; TH = M/2; DL = 0.1*M
def job(a):
    N, lam, k, budget, tlim = a
    P = int(round(lam*N/M)); seed = int(1_000_000 + N*1000 + int(lam*10)*20 + k)
    inst = Instance(N, P, M, TH, DL, q=1.0, epochs=1, seed=seed); inst.plant(np.random.default_rng(seed+3))
    t0 = time.time(); cl, x, pool = encode(inst)
    with Solver(name='cadical195', bootstrap_with=cl) as s:
        s.conf_budget(budget)
        tm = Timer(tlim, lambda: s.interrupt()); tm.start()
        r = s.solve_limited(expect_interrupt=True); tm.cancel()
        st = s.accum_stats(); model = s.get_model() if r else None
    ok = None
    if model:
        ms = set(l for l in model if l > 0)
        seq = [next(mu for mu in range(P) if x[mu, t] in ms) for t in range(P)]
        ok = bool((inst.run(seq) == inst.Jf).all())
    return dict(N=N, lam=lam, P=P, k=k, seed=seed, res=r, conflicts=st.get('conflicts', -1),
                time=round(time.time()-t0, 1), verified=ok, budget=budget, tlim=tlim)
if __name__ == '__main__':
    budget = int(sys.argv[1]); tlim = float(sys.argv[2]); nw = int(sys.argv[3])
    jobs = [(N, 4, k, budget, tlim) for (N, ks) in JOBS for k in ks]
    with Pool(nw) as p, open('exp3_bsf.jsonl', 'a') as f:
        for r in p.imap(job, jobs):
            print(json.dumps(r), file=f, flush=True)
