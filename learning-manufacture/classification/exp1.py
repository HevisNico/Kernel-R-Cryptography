"""Exp 1 (+ t=1 baseline): SAT recovery cost of a natural guarded learner vs n at fixed overlap c=k/n.
Usage: python3 exp1.py OUT.jsonl t_list c_list n_list reps budget tlim workers"""
import sys, json, random, time
from multiprocessing import Pool
from guarded import instance, solve_t1, solve_t2
def job(a):
    t, c, n, rep, budget, tlim = a
    rng = random.Random(hash((t, int(c*100), n, rep)) & 0xffffffff)
    rng = random.Random(1000003*t + 10007*int(c*100) + 101*n + rep)
    C = t
    L, g, wrote = instance(n, c, t, C, rng)
    r = (solve_t1 if t == 1 else solve_t2)(n, L, g, budget, tlim)
    r.update(t=t, C=C, c=c, n=n, rep=rep, k=len(L), written=len(wrote), W=sum(1 for x in g if x > 0),
             g2=sum(1 for x in g if x == 2))
    return r
if __name__ == '__main__':
    out, ts, cs, ns = sys.argv[1], [int(x) for x in sys.argv[2].split(',')], [float(x) for x in sys.argv[3].split(',')], [int(x) for x in sys.argv[4].split(',')]
    reps, budget, tlim, nw = int(sys.argv[5]), int(sys.argv[6]), float(sys.argv[7]), int(sys.argv[8])
    alive = {(t, c) for t in ts for c in cs}
    with Pool(nw) as p, open(out, 'a') as f:
        for n in ns:
            jobs = [(t, c, n, r, budget, tlim) for (t, c) in sorted(alive) for r in range(reps)]
            if not jobs: break
            res = {}
            for r in p.imap_unordered(job, jobs):
                print(json.dumps(r), file=f, flush=True); res.setdefault((r['t'], r['c']), []).append(r)
            for key, rs in res.items():
                uns = sum(1 for r in rs if r['res'] is not True)
                if uns * 2 >= len(rs): alive.discard(key); print('stop', key, 'at n', n, flush=True)
