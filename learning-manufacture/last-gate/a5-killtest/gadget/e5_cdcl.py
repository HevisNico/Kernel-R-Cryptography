"""E5 [V]: CDCL growth on the A5 CSP (= Vecu on D), symmetric support encoding (csp_cnf), and optionally on the
gadget's exact-cover CNF restricted to the D-state (mode 'gadget').
CaDiCaL in a child process killed at TL seconds (pysat's interrupt timer is not honoured)."""
import sys, random, json, time, multiprocessing as mp
sys.path.insert(0, '.')
from a5lib import *

def gadget_cnf(n, W, b):
    """exact-cover CNF of the D-state: one variable per lesson inside s_b, each port of s_b \\ H covered exactly once."""
    from pysat.card import CardEnc, EncType
    K = Gadget(n, W, restrict_b=b); s = K.D_state(b); hub = set(K.hub)
    inside = [i for i, L in enumerate(K.lessons) if L <= s]
    vid = {i: k + 1 for k, i in enumerate(inside)}; top = len(inside)
    byport = {}
    for i in inside:
        for p in K.lessons[i] - hub: byport.setdefault(p, []).append(vid[i])
    cls = []
    for p in s - hub:
        lits = byport.get(p, []); cls.append(lits)
        if len(lits) > 1:
            enc = CardEnc.atmost(lits, bound=1, top_id=top, encoding=EncType.seqcounter); cls += enc.clauses; top = max(top, enc.nv)
    return cls

_CLS = None
def _solve(q):
    from pysat.solvers import Cadical153
    S = Cadical153(bootstrap_with=_CLS); r = S.solve(); q.put((r, S.accum_stats().get('conflicts')))
def run(cls, TL):
    global _CLS
    _CLS = cls
    q = mp.Queue(); p = mp.get_context('fork').Process(target=_solve, args=(q,)); t = time.time(); p.start()
    p.join(TL)
    if p.is_alive():
        p.terminate(); p.join(); return 'timeout', None, round(time.time() - t, 1)
    r, c = q.get(); return r, c, round(time.time() - t, 1)

if __name__ == '__main__':
    mode = sys.argv[1]; d = int(sys.argv[2]); sizes = [int(v) for v in sys.argv[3].split(',')]
    NT = int(sys.argv[4]); TL = float(sys.argv[5]); budget = float(sys.argv[6]) if len(sys.argv) > 6 else 1500
    rng = random.Random(500 + d + (0 if mode == 'csp' else 7))
    out = open('logs/e5_%s_d%d.jsonl' % (mode, d), 'a'); t0 = time.time()
    for n in sizes:
        for trial in range(NT):
            W = regular(n, d, rng); m = len(W)
            x = [rng.randrange(G) for _ in range(n)]; bp = phi(W, x)
            br = [rng.randrange(G) for _ in range(m)]
            rec = dict(mode=mode, d=d, n=n, m=m, trial=trial)
            for kind, b in (('planted', bp), ('random', br)):
                cls = csp_cnf(n, W, b)[0] if mode == 'csp' else gadget_cnf(n, W, b)
                r, c, tt = run(cls, TL)
                rec[kind] = r; rec['conf_' + kind] = c; rec['t_' + kind] = tt
            out.write(json.dumps(rec) + '\n'); out.flush(); print(rec, flush=True)
            if time.time() - t0 > budget: sys.exit(0)
