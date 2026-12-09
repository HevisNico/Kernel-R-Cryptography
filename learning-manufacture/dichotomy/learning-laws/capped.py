"""Capped regime 2 <= C < t < 2C with 2-port lessons (first cell: k=2, t=3, C=2).

Peel rule (capped): writer uv can be last iff min(C,a)+min(C,b) <= t-1, a,b = other writers at u,v.
For (t,C)=(3,2): removable iff an endpoint is a leaf, or both endpoints have degree <= 2.

H1 (conjecture, tested here): for (3,2), target g is lived iff some writer set S with the right counts
(exactly g_p if g_p<2, >= 2 if g_p=2) and all non-writers blocked is a PSEUDOFOREST (<= 1 cycle per
component).  Proof sketch of <=: unicyclic components peel (leaves first, then a bare cycle);
=> is the open half (a peelable S may have several cycles; the claim is that a pseudoforest
sub-witness always exists).
"""
import random, itertools, sys
from collections import Counter
from law import *

rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 5)
TR = int(sys.argv[2]) if len(sys.argv) > 2 else 300


def pseudoforest(edges):
    parent = {}
    cyc = {}
    def f(x):
        while parent.setdefault(x, x) != x:
            parent[x] = parent[parent[x]]; x = parent[x]
        return x
    for (u, v) in edges:
        a, b = f(u), f(v)
        if a == b:
            if cyc.get(a):
                return False
            cyc[a] = True
        else:
            if cyc.get(a) and cyc.get(b):
                return False
            parent[a] = b
            cyc[b] = cyc.get(a, False) or cyc.get(b, False)
    return True


def count_ok(law, n, c, S, g):
    return state_of(law, n, c, S) == tuple(g) and all(not passes(law, tuple(g), c[i]) for i in range(len(c)) if i not in S)


stats = Counter()
examples = []
for trial in range(TR):
    n = rng.randint(3, 7); m = rng.randint(3, min(11, n * (n - 1) // 2))
    E = rng.sample(list(itertools.combinations(range(n), 2)), m)
    c = [tuple(e) for e in E]
    law = (3, 2, 1, 'sum')
    F = finals_dp(law, n, c)
    # all count-feasible targets
    cand = set()
    for r in range(m + 1):
        for S in itertools.combinations(range(m), r):
            g = state_of(law, n, c, S)
            if count_ok(law, n, c, S, g):
                cand.add(g)
                key = g
    for g in cand:
        Ss = [S for r in range(m + 1) for S in itertools.combinations(range(m), r) if count_ok(law, n, c, S, g)]
        lived = g in F
        pf = any(pseudoforest([c[i] for i in S]) for S in Ss)
        stats[('H1 lived <=> pseudoforest witness', lived == pf)] += 1
        stats[('targets: count-feasible but not lived (order matters)', not lived)] += 1
        if lived != pf and len(examples) < 3:
            examples.append((n, c, g))
for k in sorted(stats, key=str):
    print(k, stats[k])
for ex in examples:
    print('counterexample', ex)
