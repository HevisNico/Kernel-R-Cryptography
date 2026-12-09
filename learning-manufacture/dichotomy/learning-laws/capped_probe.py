"""Capped cells 2 <= C < t < kC: how often is a count-feasible target (counts + blocking) NOT lived?
If never, the cell collapses to its count CSP (exactly-g below the cap, at-least-C at the cap)."""
import random, itertools, sys
from collections import Counter
from law import *
rng = random.Random(9)
cells = [(2, 3, 2), (2, 4, 3), (2, 5, 3), (3, 4, 2), (3, 5, 2), (3, 7, 3)]
for (k, t, C) in cells:
    law = (t, C, 1, 'sum'); st = Counter(); ex = None
    for trial in range(250):
        n = rng.randint(3, 7); m = rng.randint(3, 10)
        pool = list(itertools.combinations(range(n), k))
        if len(pool) < 3: continue
        c = [tuple(T) for T in rng.sample(pool, min(m, len(pool)))]
        F = finals_dp(law, n, c)
        cand = set()
        for mask in range(1 << len(c)):
            S = [i for i in range(len(c)) if mask >> i & 1]
            g = state_of(law, n, c, S)
            if all(not passes(law, g, c[i]) for i in range(len(c)) if i not in S):
                cand.add(g)
        for g in cand:
            st['count-feasible'] += 1
            if g not in F:
                st['order bites'] += 1
                if ex is None: ex = (n, c, g)
    print('cell k=%d t=%d C=%d:' % (k, t, C), dict(st), 'example:', ex)
