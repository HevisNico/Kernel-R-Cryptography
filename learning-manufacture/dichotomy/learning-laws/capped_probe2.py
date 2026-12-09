import random, itertools, sys
from collections import Counter
from law import *
rng = random.Random(int(sys.argv[1]))
cells = [(2, 5, 3), (3, 5, 2), (2, 7, 4)]
for (k, t, C) in cells:
    law = (t, C, 1, 'sum'); st = Counter(); ex = None
    for trial in range(int(sys.argv[2])):
        n = rng.randint(4, 7); m = rng.randint(6, 13)
        pool = list(itertools.combinations(range(n), k))
        c = [tuple(T) for T in rng.sample(pool, min(m, len(pool)))]
        F = finals_dp(law, n, c)
        seen = set()
        for mask in range(1 << len(c)):
            S = [i for i in range(len(c)) if mask >> i & 1]
            g = state_of(law, n, c, S)
            if g in seen: continue
            if all(not passes(law, g, c[i]) for i in range(len(c)) if i not in S):
                seen.add(g); st['count-feasible'] += 1
                if g not in F:
                    st['order bites'] += 1
                    if ex is None: ex = (n, c, g)
    print('cell k=%d t=%d C=%d:' % (k, t, C), dict(st), 'example:', ex); sys.stdout.flush()
