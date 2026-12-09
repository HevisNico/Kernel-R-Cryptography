"""Shared helpers: witness replay through the simulator, brute-force exact cover."""
import itertools
from law import *


def replay(law, n, c, S, g):
    """Rebuild a lived order from writer set S by reverse greedy peeling, then run everything."""
    S = list(S); rev = []
    while S:
        for j, i in enumerate(S):
            rest = S[:j] + S[j + 1:]
            if passes(law, state_of(law, n, c, rest), c[i]):
                rev.append(i); S = rest; break
        else:
            return False
    order = rev[::-1] + [i for i in range(len(c)) if i not in rev]
    return run(law, n, c, order)[0] == tuple(g)


def exact_cover(n, fam, W):
    for r in range(len(fam) + 1):
        for P in itertools.combinations(fam, r):
            if sum(len(x) for x in P) == len(W) and set().union(*map(set, P)) == W if P else not W:
                return True
    return False


