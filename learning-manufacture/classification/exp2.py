"""Exp 2 runner: guards + weak depression.  Usage: exp2.py OUT q_list c c0 n_list reps budget tlim workers"""
import sys, json, random
from multiprocessing import Pool
from depress import instance
from depress2 import solve
def job(a):
    q, c, c0, n, rep, budget, tlim = a
    rng = random.Random(900001*rep + 7919*n + int(c*100))   # same curriculum/order for every q (mask drawn from same stream)
    L, sig, R, order, g = instance(n, c, c0, q, rng)
    r = solve(n, L, sig, R, g, budget, tlim)
    r.update(q=q, c=c, c0=c0, n=n, rep=rep, ones=sum(g), k=len(L))
    return r
if __name__ == '__main__':
    out = sys.argv[1]; qs = [float(x) for x in sys.argv[2].split(',')]; c = float(sys.argv[3]); c0 = float(sys.argv[4])
    ns = [int(x) for x in sys.argv[5].split(',')]; reps, budget, tlim, nw = int(sys.argv[6]), int(sys.argv[7]), float(sys.argv[8]), int(sys.argv[9])
    alive = set(qs)
    with Pool(nw) as p, open(out, 'a') as f:
        for n in ns:
            jobs = [(q, c, c0, n, r, budget, tlim) for q in sorted(alive) for r in range(reps)]
            if not jobs: break
            res = {}
            for r in p.imap_unordered(job, jobs):
                print(json.dumps(r), file=f, flush=True); res.setdefault(r['q'], []).append(r)
            for q, rs in res.items():
                if 2*sum(1 for r in rs if r['res'] is not True) >= len(rs): alive.discard(q); print('stop', q, n, flush=True)
