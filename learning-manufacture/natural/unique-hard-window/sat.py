"""Stage B: CaDiCaL 1.5.3 (pysat) cost of finding a cover of W from (curriculum, W), curriculum published SORTED
(triples inside W in lexicographic order; never lived order). Then uniqueness: DLX cap 2; if incomplete, CaDiCaL with a
blocking clause on P (second-cover search) with a conflict budget. Every model verified."""
import sys, os, json, time, math, numpy as np
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import Inst, check
from cell import seed_of, dlx
from pysat.solvers import Cadical153

def build(I, order):
    pos = {j: t + 1 for t, j in enumerate(order)}
    s = Cadical153()
    for p in range(I.w):
        l = sorted(pos[j] for j in I.inc[p]); s.add_clause(l)
        for a in range(len(l)):
            for b in range(a + 1, len(l)): s.add_clause([-l[a], -l[b]])
    return s, pos

def model_set(s, order):
    return frozenset(order[v - 1] for v in s.get_model() if v > 0)

def one(args):
    n, c, i, B, B2, t_dlx = args
    seed = seed_of(n, c, i); I = Inst(n, c, seed); t0 = time.time()
    Pidx = frozenset(np.where(I.isP)[0].tolist())
    order = sorted(range(I.m), key=lambda j: tuple(I.les[j]))
    out = dict(n=n, c=c, i=i, seed=seed, N=I.w, M=I.m - len(Pidx))
    s, pos = build(I, order); s.conf_budget(B); tt = time.time(); r = s.solve_limited()
    out['sat_res'] = r; out['sat_conf'] = s.accum_stats().get('conflicts', 0); out['sat_t'] = round(time.time() - tt, 2)
    if r:
        sol = model_set(s, order); assert check(I.les, I.w, sol); out['sat_isP'] = sol == Pidx
    s.delete()
    sols, comp, nodes = dlx(I, 2, t_dlx)
    for x in sols: assert check(I.les, I.w, x)
    out['dlx_n'] = len(sols); out['dlx_complete'] = comp; out['dlx_second'] = any(x != Pidx for x in sols)
    if comp: assert Pidx in sols
    second = out['dlx_second'] or (r and not out['sat_isP'])
    if comp or second:
        out['unique'] = (not second)
    else:
        s, pos = build(I, order); s.add_clause([-pos[j] for j in Pidx]); s.conf_budget(B2); tt = time.time(); r2 = s.solve_limited()
        out['blk_res'] = r2; out['blk_conf'] = s.accum_stats().get('conflicts', 0); out['blk_t'] = round(time.time() - tt, 2)
        if r2:
            sol = model_set(s, order); assert check(I.les, I.w, sol) and sol != Pidx; out['unique'] = False
        elif r2 is False: out['unique'] = True
        else: out['unique'] = None
        s.delete()
    out['time'] = round(time.time() - t0, 1)
    return out

if __name__ == '__main__':
    jobs = []
    spec = json.loads(sys.argv[1]); outf = sys.argv[2]; procs = int(sys.argv[3])
    for n, cs in spec:
        for c in cs:
            for i in range(12): jobs.append((n, c, i, 400000, 400000, 10))
    with Pool(procs) as pool, open(outf, 'a') as f:
        for o in pool.imap_unordered(one, jobs):
            f.write(json.dumps(o) + '\n'); f.flush()
            print(o['n'], o['c'], o['i'], 'sat', o['sat_res'], o['sat_conf'], o.get('sat_isP'), 'uniq', o['unique'], o.get('blk_res'), o['time'], flush=True)
