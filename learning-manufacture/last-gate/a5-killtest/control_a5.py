"""Control A5: equations x_{j1} x_{j2} x_{j3} = b_j over the alternating group A5 (RHS selectors), at the CSP
level (the exact-cover gadget has 60^2 Con lessons per (constraint, value): too large to build).
Engines: CDCL on one-hot encoding (refute random b / solve planted), min-conflicts local search on planted,
single-variable switch check, latin check."""
import sys, random, itertools, json, time, threading
from pysat.solvers import Cadical153
from pysat.card import CardEnc
# A5 as even permutations of 5 points
perms = [p for p in itertools.permutations(range(5)) if sum(1 for i in range(5) for j in range(i + 1, 5) if p[i] > p[j]) % 2 == 0]
idx = {p: i for i, p in enumerate(perms)}; G = len(perms)
mul = [[idx[tuple(a[b[i]] for i in range(5))] for b in perms] for a in perms]   # (a*b)(i) = a(b(i))
inv = [next(j for j in range(G) if mul[i][j] == idx[tuple(range(5))]) for i in range(G)]
assert G == 60
rng = random.Random(5)
def prod3(a, b, c): return mul[mul[a][b]][c]
# latin: any two coordinates determine the third; one-variable switch impossible (changing one var changes product)
def encode(W, b, n):
    var = lambda v, g: v * G + g + 1
    cls = []
    for v in range(n):
        cls.append([var(v, g) for g in range(G)])
        cls += CardEnc.atmost([var(v, g) for g in range(G)], bound=1, top_id=n * G + 10 ** 6 + v * 4000, encoding=1).clauses
    for j, (u, v, w) in enumerate(W):
        for a in range(G):
            for c in range(G):
                z = mul[mul[inv[c]][inv[a]]][b[j]]       # a*c... solve a * y * z ... below: x_u=a, x_v=c => x_w = (a c)^{-1} b
                z = mul[inv[mul[a][c]]][b[j]]
                cls.append([-var(u, a), -var(v, c), var(w, z)])
    return cls
def minconf(W, b, n, steps):
    occ = [[] for _ in range(n)]
    for j, w in enumerate(W):
        for v in w: occ[v].append(j)
    x = [rng.randrange(G) for _ in range(n)]
    def bad(j): u, v, w = W[j]; return prod3(x[u], x[v], x[w]) != b[j]
    B = set(j for j in range(len(W)) if bad(j))
    for st in range(steps):
        if not B: return True, st
        j = rng.choice(tuple(B)); v = rng.choice(W[j])
        best = None
        for g in range(G):
            old = x[v]; x[v] = g
            c = sum(1 for jj in occ[v] if bad(jj)); x[v] = old
            if best is None or c < best[0] or (c == best[0] and rng.random() < 0.3): best = (c, g)
        x[v] = best[1] if rng.random() > 0.1 else rng.randrange(G)
        for jj in occ[v]:
            if bad(jj): B.add(jj)
            else: B.discard(jj)
    return False, steps
if __name__ == '__main__':
    out = open('logs/control_a5.jsonl', 'w')
    t0 = time.time()
    for n in [8, 12, 16, 20, 24, 32]:
        m = int(1.5 * n)
        for trial in range(5):
            W = [tuple(rng.sample(range(n), 3)) for _ in range(m)]
            x = [rng.randrange(G) for _ in range(n)]; bp = [prod3(x[u], x[v], x[w]) for u, v, w in W]
            br = [rng.randrange(G) for _ in range(m)]
            rec = dict(n=n, m=m, trial=trial)
            for kind, b in (('random', br), ('planted', bp)):
                S = Cadical153(bootstrap_with=encode(W, b, n))
                tm = threading.Timer(240, lambda: S.interrupt()); tm.start()
                ts = time.time(); r = S.solve_limited(expect_interrupt=True); el = time.time() - ts; tm.cancel()
                rec['cdcl_' + kind] = r; rec['conf_' + kind] = S.accum_stats().get('conflicts'); rec['time_' + kind] = round(el, 2); S.delete()
            ok, st = minconf(W, bp, n, 2000 * n); rec['minconf_planted_ok'] = ok; rec['minconf_steps'] = st
            out.write(json.dumps(rec) + '\n'); out.flush()
            if time.time() - t0 > 1450: sys.exit(0)
        print('a5', n, round(time.time() - t0), flush=True)
