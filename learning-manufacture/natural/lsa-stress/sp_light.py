"""Large-n SP diagnostics: complexity, AUC of SP marginals, one greedy SP-decimation and one BP-decimation run (no restarts)."""
import sys, json, time, os
import numpy as np
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import Inst, auc
from sp import Solver, decimate

def one(args):
    n, c, seed = args
    I = Inst(n, c, seed); S = Solver(I); S.reset(); t0 = time.time()
    eta, Wp, Wm, W0 = S.sp(rng=np.random.default_rng(seed), nostar=True, iters=2000)
    out = dict(n=n, c=c, seed=seed, w=I.w, sigma_per_port=S.complexity / I.w, sp_W0=float(W0.mean()), sp_conv=bool(S.sp_conv), auc_sp=auc(Wp, I.isP))
    d = decimate(I, 'sp', 0.0, seed, tlim=600); out['sp_dec'] = bool(d['ok']); out['sp_dec_cov'] = d.get('covered', 1.0)
    d = decimate(I, 'bp', 0.0, seed, tlim=600); out['bp_dec'] = bool(d['ok']); out['bp_dec_cov'] = d.get('covered', 1.0)
    out['time'] = round(time.time() - t0, 1); return out

if __name__ == "__main__":
    ns = [int(x) for x in sys.argv[1].split(',')]; cs = [float(x) for x in sys.argv[2].split(',')]
    reps = int(sys.argv[3]); outf = sys.argv[4]
    jobs = [(n, c, 300000 + 1000 * int(10 * c) + n * 7 + 31 * r) for n in ns for c in cs for r in range(reps)]
    with Pool(int(sys.argv[5]) if len(sys.argv) > 5 else 4) as pool, open(outf, 'a') as f:
        for o in pool.imap_unordered(one, jobs):
            f.write(json.dumps(o) + '\n'); f.flush(); print(o, flush=True)
