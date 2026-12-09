"""Order bites at t = 2C-1 too: K_{C, C+1} with all targets C (count-feasible, unlived)."""
import itertools
from law import *
for C in (2, 3, 4):
    t = 2 * C - 1
    U = list(range(C + 1)); X = list(range(C + 1, 2 * C + 1))
    c = [(u, x) for u in U for x in X]
    n = 2 * C + 1
    g = tuple([C] * n)
    law = (t, C, 1, 'sum')
    S_all = tuple(range(len(c)))
    countok = state_of(law, n, c, S_all) == g
    lived = lived_search(law, n, c, g) is not None
    print('C=%d t=%d K_{%d,%d}: counts ok=%s, lived=%s' % (C, t, C + 1, C, countok, lived))
