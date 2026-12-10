"""E1: binding / switches. Pasts of planted s_b <-> preimages of b. Curriculum-wide binding: local switches."""
import sys, random, itertools, json, time
sys.path.insert(0, '.')
from ktarget import *
from pysat.solvers import Cadical153
out = open("logs/e1_binding%s.jsonl" % ("" if len(sys.argv) < 3 else "_" + sys.argv[2]), "w")
P = int(sys.argv[1], 16) if len(sys.argv) > 1 else PA
# deterministic: insensitive (a, i) pairs => switch of 2(1+deg v) lessons for every variable, every wiring
ins = sum(1 for a in itertools.product((0, 1), repeat=5) for i in range(5)
          if pval(P, a) == pval(P, tuple(a[t] ^ (t == i) for t in range(5))))
print('P', hex(P), 'insensitive (a,i) pairs out of 160:', ins, flush=True)
out.write(json.dumps({'P': hex(P), 'insensitive_pairs': ins}) + '\n')
random.seed(7)
CAP = 40
t0 = time.time()
for n in [16, 24, 32, 48, 64]:
    for D in [1.5, 2, 3, 4]:
        m = int(D * n)
        for trial in range(20):
            W = random_wiring(n, m)
            x = [random.randint(0, 1) for _ in range(n)]
            b = evalf(P, W, x)
            cls = csp_cnf(P, W, b, n)
            sols = []
            with Cadical153(bootstrap_with=cls) as S:
                while len(sols) < CAP and S.solve():
                    md = S.get_model(); y = [1 if md[v] > 0 else 0 for v in range(n)]
                    sols.append(y)
                    S.add_clause([-(v + 1) if y[v] else (v + 1) for v in range(n)])
                complete = len(sols) < CAP
            others = [y for y in sols if y != x]
            dist = [sum(a != c for a, c in zip(x, y)) for y in others]
            # lessons in symmetric difference of the two pasts (each changed var: 2 Var lessons; each changed constraint: 2 Con lessons)
            sw = []
            for y in others:
                dv = sum(a != c for a, c in zip(x, y))
                dc = sum(1 for w in W if any(x[v] != y[v] for v in w))
                sw.append(2 * dv + 2 * dc)
            deg = [0] * n
            for w in W:
                for v in w: deg[v] += 1
            free = sum(1 for d in deg if d == 0)
            # single-variable switches at x: flipping v keeps all its constraints
            single = 0
            for v in range(n):
                y = x[:]; y[v] ^= 1
                if all(pval(P, tuple(y[u] for u in w)) == b[j] for j, w in enumerate(W) if v in w):
                    single += 1
            rec = dict(n=n, D=D, m=m, trial=trial, npasts=len(sols), complete=complete,
                       mindist=min(dist) if dist else None, minswitch=min(sw) if sw else None,
                       free_vars=free, single_switch_vars=single)
            out.write(json.dumps(rec) + '\n'); out.flush()
        print(n, D, 'done', round(time.time() - t0), flush=True)
        if time.time() - t0 > 1400: sys.exit(0)
