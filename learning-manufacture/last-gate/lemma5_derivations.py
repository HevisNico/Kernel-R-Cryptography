# For good roots at minimal uncoverable sets: size of the smallest derivation tree (lessons added, tree count)
import os
import sys, random, statistics
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cover import Cover
from reg import regular
from kappa_cegar import kappa1
from prover_sim import shrink
INF = 10**9
def dercost(C, S, Q, a):
    S = set(S); Kx = {}
    for j in Q:
        for v in C[j]: Kx[v] = j
    inc = {}
    for j, t in enumerate(C):
        for v in t: inc.setdefault(v, []).append(j)
    cost = {x: INF for x in S}; changed = True
    while changed:
        changed = False
        for x in S:
            for L in inc[x]:
                if L == Kx.get(x): continue
                Ls = set(C[L]); c = 1
                for K in set(Kx[v] for v in Ls - {x} if v in Kx):
                    if K == Kx.get(x): continue
                    for y in (set(C[K]) & S) - Ls: c += cost[y]
                if c < cost[x]: cost[x] = c; changed = True
    return cost[a]
rng = random.Random(9)
for n in [int(a) for a in sys.argv[1].split(',')]:
    cs = []
    for _ in range(int(sys.argv[2])):
        C = regular(n, 4, rng); k, it, S0 = kappa1(n, C, rng, 30)
        if k is None or isinstance(S0, str): continue
        cv = Cover(n, C)
        for S in [S0, shrink(cv, list(range(n)), rng)]:
            for a in S:
                Q = cv.coverable([v for v in S if v != a]); Q = [j for j in Q if set(C[j]) & set(S)]
                c = dercost(C, S, Q, a)
                if c < INF: cs.append(c)
    print(n, 'good roots:', len(cs), 'min derivation tree size: median', statistics.median(cs), 'max', max(cs),
          'min', min(cs), flush=True)
