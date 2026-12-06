"""Stage C: BP-guided CaDiCaL (phases: top |W|/3 BP-marginal triples set true, sorted curriculum) with a conflict budget,
plus plain sorted CaDiCaL for the same instances. Every model verified and compared with P."""
import sys, os, json, time, numpy as np
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import Inst, check
from cell import seed_of
from sat import build, model_set
from sp import Solver
def one(args):
    n, c, i, B, plain = args
    seed = seed_of(n, c, i); I = Inst(n, c, seed); Pidx = frozenset(np.where(I.isP)[0].tolist())
    order = sorted(range(I.m), key=lambda j: tuple(I.les[j]))
    out = dict(n=n, c=c, i=i, seed=seed, N=I.w)
    S = Solver(I); S.reset(); _, lm = S.bp(iters=1000)
    top = set(np.argsort(-lm)[:I.w // 3].tolist())
    for tag in ({True: ['plain', 'bpph'], False: ['bpph'], 'p': ['plain']}[plain]):
        s, pos = build(I, order)
        if tag == 'bpph': s.set_phases([pos[j] if j in top else -pos[j] for j in order])
        s.conf_budget(B); t = time.time(); r = s.solve_limited()
        out[tag + '_res'] = r; out[tag + '_conf'] = s.accum_stats().get('conflicts', 0); out[tag + '_t'] = round(time.time() - t, 1)
        if r:
            sol = model_set(s, order); assert check(I.les, I.w, sol); out[tag + '_isP'] = sol == Pidx
        s.delete()
    return out
if __name__ == '__main__':
    spec = json.loads(sys.argv[1]); outf = sys.argv[2]; B = int(sys.argv[3])
    jobs = [(n, c, i, B, pl) for n, cs, pl in spec for c in cs for i in range(12)]
    with Pool(1) as pool, open(outf, 'a') as f:
        for o in pool.imap_unordered(one, jobs):
            f.write(json.dumps(o) + '\n'); f.flush(); print(o, flush=True)
