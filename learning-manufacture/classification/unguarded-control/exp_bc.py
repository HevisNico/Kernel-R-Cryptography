"""Exp B/C runner. Usage: exp_bc.py OUT series(t:C,...) c_list n_list reps budget tlim workers
Seed: random.Random(1000003*t + 10007*int(100c) + 101*n + rep + 500009*(C-t)) -> for C==t identical to M1 exp1 instances."""
import sys, json, random
from multiprocessing import Pool
from capped import instance, solve, order_probe
def job(a):
    t, C, c, n, rep, budget, tlim = a
    rng = random.Random(1000003*t + 10007*int(round(c*100)) + 101*n + rep + 500009*(C-t))
    L, g, wrote, lived = instance(n, c, t, C, rng)
    frac, ndist = order_probe(n, L, g, t, C, random.Random(rep*7+n), 100)
    r = solve(n, L, g, t, C, budget, tlim)
    r.update(t=t, C=C, c=c, n=n, rep=rep, k=len(L), written=len(wrote), budget=budget,
             probe_same=frac, probe_distinct=ndist, gsum=sum(g))
    return r
if __name__ == '__main__':
    out = sys.argv[1]; ser = [tuple(int(v) for v in x.split(':')) for x in sys.argv[2].split(',')]
    cs = [float(x) for x in sys.argv[3].split(',')]; ns = [int(x) for x in sys.argv[4].split(',')]
    reps, budget, tlim, nw = int(sys.argv[5]), int(sys.argv[6]), float(sys.argv[7]), int(sys.argv[8])
    alive = {(t, C, c) for (t, C) in ser for c in cs}
    with Pool(nw) as p, open(out, 'a') as f:
        for n in ns:
            jobs = [(t, C, c, n, r, budget, tlim) for (t, C, c) in sorted(alive) for r in range(reps)]
            if not jobs: break
            res = {}
            for r in p.imap_unordered(job, jobs):
                print(json.dumps(r), file=f, flush=True); res.setdefault((r['t'], r['C'], r['c']), []).append(r)
            for key, rs in res.items():
                if 2*sum(1 for r in rs if r['res'] is not True) >= len(rs): alive.discard(key); print('stop', key, n, flush=True)
            print('done n', n, flush=True)
