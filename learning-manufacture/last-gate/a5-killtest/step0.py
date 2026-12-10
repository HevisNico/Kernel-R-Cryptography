import sys, random, itertools
sys.path.insert(0, '.')
from ktarget import *
from pysat.solvers import Cadical153
from functools import lru_cache
random.seed(1)
print('3-forcing PA', three_forcing(PA), 'PB', three_forcing(PB), 'MAJ5', three_forcing(MAJ5))

def ec_sat(G, s):
    cls, var, cand = cover_cnf(G, s)
    if any(len(c) == 0 for c in cls): return False
    with Cadical153(bootstrap_with=cls) as S:
        return S.solve()

# (1) exhaustive literal learner over ALL orders, tiny k=3 variant (MAJ3), all finals
def exhaustive_finals(G, t):
    LH = [frozenset(set(L) | set(G.H)) for L in G.les]
    N = len(LH)
    finals = set()
    sys.setrecursionlimit(10000)
    @lru_cache(maxsize=None)
    def go(state, rem):
        if rem == 0:
            return frozenset([state])
        out = set()
        g = state
        for li in range(N):
            if rem >> li & 1:
                T = LH[li]
                load = sum(1 for p in T if g >> p & 1)
                if load < t and any(not (g >> p & 1) for p in T):
                    ng = g
                    for p in T: ng |= 1 << p
                else:
                    ng = g
                out |= go(ng, rem & ~(1 << li))
        return frozenset(out)
    return go(0, (1 << N) - 1)

MAJ3 = sum(1 << x for x in range(8) if bin(x).count('1') >= 2)
bad = 0; checked = 0
for trial in range(6):
    n = 3; W = [tuple(random.sample(range(n), 3))]
    G = Gadget(MAJ3, W, n, nh=1, k=3)
    t = len(G.H) + 1
    fin = exhaustive_finals(G, t)
    # maximal packing unions (with hubs)
    les = G.les; N = len(les); mp = set()
    for r in range(1, N + 1):
        pass
    def packings(i, used, chosen):
        if i == N:
            if chosen and all((les[l] & used) for l in range(N) if l not in chosen):
                st = used | set(G.H); mp.add(sum(1 << p for p in st))
            return
        packings(i + 1, used, chosen)
        if not (les[i] & used):
            packings(i + 1, used | les[i], chosen | {i})
    packings(0, frozenset(), frozenset())
    checked += 1
    if set(fin) != mp: bad += 1
    for b in itertools.product((0, 1), repeat=1):
        s = G.state_b(b); sm = sum(1 << p for p in s)
        inr = any(evalf(MAJ3, W, x) == list(b) for x in itertools.product((0, 1), repeat=n))
        if (sm in fin) != inr: bad += 1
print('exhaustive all-orders (k=3, MAJ3, n=3, m=1): instances', checked, 'mismatches', bad, '| finals == maximal packing unions')

# (2) k=5, PA: every b, exact cover <=> range ; literal run with constructed order hits s_b; random orders never hit s_b when b not in range
mism = 0; tot = 0; lit_hits = 0; lit_false = 0; rand_runs = 0
for n, m in [(5, 1), (6, 2), (7, 3), (5, 6), (5, 7), (6, 8)]:
    for trial in range(3):
        W = random_wiring(n, m)
        G = Gadget(PA, W, n, nh=1)
        t = len(G.H) + 1
        LH = [frozenset(set(L) | set(G.H)) for L in G.les]
        rng_set = {tuple(evalf(PA, W, x)) for x in itertools.product((0, 1), repeat=n)}
        for b in itertools.product((0, 1), repeat=m):
            s = G.state_b(b); tot += 1
            ec = ec_sat(G, s)
            if ec != (b in rng_set): mism += 1
            target = tuple(1 if p in s else 0 for p in range(G.nports))
            if b in rng_set:
                x = next(x for x in itertools.product((0, 1), repeat=n) if tuple(evalf(PA, W, x)) == b)
                cov = [G.lname.index(('Var', v, x[v])) for v in range(n)] + \
                      [G.lname.index(('Con', j, tuple(x[v] for v in W[j]))) for j in range(m)]
                rest = [l for l in range(len(LH)) if l not in cov]; random.shuffle(rest)
                g, wr = literal_run(LH, cov + rest, t, 1, G.nports)
                lit_hits += (g == target)
            else:
                for _ in range(30):
                    o = list(range(len(LH))); random.shuffle(o)
                    g, wr = literal_run(LH, o, t, 1, G.nports); rand_runs += 1
                    if g == target: lit_false += 1
print('k=5 PA: states', tot, 'mismatch(exact cover vs range)', mism,
      '| constructed orders reaching s_b:', lit_hits, '| random orders reaching an unlived s_b:', lit_false, 'of', rand_runs)
