"""E5: CDCL (CaDiCaL) refutation of random b near threshold, with a hard wall-clock limit (child process),
plus vote+walk on planted, at n = 1024..2048."""
import sys, random, json, time, multiprocessing as mp
sys.path.insert(0, '.')
from ktarget import *
def refute(cls, q):
    from pysat.solvers import Cadical153
    S = Cadical153(bootstrap_with=cls); r = S.solve(); q.put((r, S.accum_stats().get('conflicts')))
if __name__ == '__main__':
    P = int(sys.argv[1], 16); tag = sys.argv[2]; sizes = [int(v) for v in sys.argv[3].split(',')]
    D = float(sys.argv[4]); NT = int(sys.argv[5]); TL = float(sys.argv[6])
    import e3_engines_lib as L
    out = open('logs/e5_%s.jsonl' % tag, 'w'); random.seed(hash(tag) & 0xfff)
    for n in sizes:
        for trial in range(NT):
            W = random_wiring(n, int(D * n)); x = [random.randint(0, 1) for _ in range(n)]; bp = evalf(P, W, x)
            br = [random.randint(0, 1) for _ in range(len(W))]
            q = mp.Queue(); pr = mp.Process(target=refute, args=(csp_cnf(P, W, br, n), q)); ts = time.time(); pr.start(); pr.join(TL)
            if pr.is_alive():
                pr.terminate(); pr.join(); res = ('timeout', None)
            else:
                res = q.get()
            el = time.time() - ts
            xv = L.vote(P, W, bp, n); sol, st = L.walk(P, W, bp, n, xv, 400 * n)
            rec = dict(n=n, D=D, trial=trial, cdcl=res[0], conf=res[1], time=round(el, 1), walk_ok=sol is not None, walk_steps=st)
            out.write(json.dumps(rec) + '\n'); out.flush(); print(rec, flush=True)
