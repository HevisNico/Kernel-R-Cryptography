"""A5 control on the selector cube: H random 3-uniform d-regular (d = 4, 5), xyz = b, RHS selectors.
CSP level = Vecu on the selector cube D (passes <-> solutions, see README.md); c_j only matters off D.
CDCL (child process, hard timeout) on random b (kept only if UNSAT is proven or timeout) and planted; min-conflicts on planted."""
import sys, random, json, time, multiprocessing as mp
import control_a5 as A   # reuses group tables, encode, minconf (control_a5 main is guarded below)
def regular(n, d, rng):
    while True:
        pts = [v for v in range(n) for _ in range(d)]; rng.shuffle(pts)
        E = [tuple(pts[3 * i:3 * i + 3]) for i in range(len(pts) // 3)]
        if all(len(set(e)) == 3 for e in E): return E
def solve(cls, q):
    from pysat.solvers import Cadical153
    S = Cadical153(bootstrap_with=cls); r = S.solve(); q.put((r, S.accum_stats().get('conflicts')))
def run(cls, TL):
    q = mp.Queue(); p = mp.Process(target=solve, args=(cls, q)); t = time.time(); p.start(); p.join(TL)
    if p.is_alive(): p.terminate(); p.join(); return 'timeout', None, round(time.time() - t, 1)
    r, c = q.get(); return r, c, round(time.time() - t, 1)
if __name__ == '__main__':
    d = int(sys.argv[1]); sizes = [int(v) for v in sys.argv[2].split(',')]; NT = int(sys.argv[3]); TL = float(sys.argv[4])
    rng = random.Random(100 + d); A.rng = rng
    out = open('logs/control_a5_reg_d%d.jsonl' % d, 'w'); t0 = time.time()
    for n in sizes:
        for trial in range(NT):
            W = regular(n, d, rng); m = len(W)
            x = [rng.randrange(60) for _ in range(n)]; bp = [A.prod3(x[u], x[v], x[w]) for u, v, w in W]
            br = [rng.randrange(60) for _ in range(m)]
            rr, cr, tr = run(A.encode(W, br, n), TL); rp, cp, tp = run(A.encode(W, bp, n), TL)
            ok, st = A.minconf(W, bp, n, 2000 * n)
            rec = dict(d=d, n=n, m=m, trial=trial, random=rr, conf_random=cr, t_random=tr, planted=rp, conf_planted=cp, t_planted=tp, minconf_ok=ok)
            out.write(json.dumps(rec) + '\n'); out.flush(); print(rec, flush=True)
            if time.time() - t0 > 1300: sys.exit(0)
