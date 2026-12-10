"""E4: scaling of CDCL (refuting random b) and of the vote+walk inverter (planted b), larger n."""
import sys, random, json, time, threading
sys.path.insert(0, '.')
from ktarget import *
from pysat.solvers import Cadical153
import e3_engines_lib as L
P = int(sys.argv[1], 16); tag = sys.argv[2]; sizes = [int(v) for v in sys.argv[3].split(',')]
D = float(sys.argv[4]); NT = int(sys.argv[5]); TL = float(sys.argv[6])
out = open('logs/e4_%s.jsonl' % tag, 'w'); random.seed(hash(tag) & 0xfff)
t0 = time.time()
for n in sizes:
    m = int(D * n)
    for trial in range(NT):
        W = random_wiring(n, m)
        x = [random.randint(0, 1) for _ in range(n)]; bp = evalf(P, W, x)
        br = [random.randint(0, 1) for _ in range(m)]
        S = Cadical153(bootstrap_with=csp_cnf(P, W, br, n))
        tm = threading.Timer(TL, lambda: S.interrupt()); tm.start()
        ts = time.time(); r = S.solve_limited(expect_interrupt=True); el = time.time() - ts
        tm.cancel(); conf = S.accum_stats().get('conflicts'); S.delete()
        xv = L.vote(P, W, bp, n)
        ts = time.time(); sol, st = L.walk(P, W, bp, n, xv, 400 * n); wt = time.time() - ts
        rec = dict(n=n, D=D, trial=trial, cdcl_random=r, conf_random=conf, cdcl_time=round(el, 2),
                   vote_acc=sum(a == c for a, c in zip(xv, x)) / n, walk_ok=sol is not None, walk_steps=st, walk_time=round(wt, 2))
        out.write(json.dumps(rec) + '\n'); out.flush()
        if time.time() - t0 > 1450: sys.exit(0)
    print(tag, n, round(time.time() - t0), flush=True)
