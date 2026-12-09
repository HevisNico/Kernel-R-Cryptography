"""P side: polynomial algorithms checked against the exact solver on every candidate target.
A1  t = 1, lessons of size <= 2, any C, dose 1, sum guard: exact cover by edges/singletons = matching.
A2  per-port guards ('veto', or 'max' with t<=C), 2-port lessons (multigraph): exact f-factor
    with forced edges, via Tutte's gadget + Edmonds matching.
"""
import random, itertools, sys
from collections import Counter
import networkx as nx
from law import *

rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 7)
TRIALS = int(sys.argv[2]) if len(sys.argv) > 2 else 300


def has_perfect_matching(G):
    M = nx.max_weight_matching(G, maxcardinality=True)
    return 2 * len(M) == G.number_of_nodes()


def algo_t1(n, c, g):
    """t=1: g in {0,1}; W = support; every lesson must meet W; writers = exact cover of W by lessons inside W."""
    if any(x not in (0, 1) for x in g):
        return False
    W = {p for p in range(n) if g[p] == 1}
    for T in c:
        if not T or not (set(T) & W):
            return False  # a lesson disjoint from W would still write
    single = {T[0] for T in c if len(T) == 1 and T[0] in W}
    G = nx.Graph()
    G.add_nodes_from(W)
    for T in c:
        if len(T) == 2 and set(T) <= W:
            G.add_edge(*T)
    # vertices with a singleton lesson may stay unmatched: add twins joined in a clique
    twins = [('s', v) for v in single]
    for v in single:
        G.add_edge(v, ('s', v))
    for a, b in itertools.combinations(twins, 2):
        G.add_edge(a, b)
    if G.number_of_nodes() % 2:
        z = ('z',)
        for a in twins:
            G.add_edge(z, a)
        if not twins:
            return False
    return has_perfect_matching(G)


def f_factor(nodes, edges, f):
    """Exact f-factor in a multigraph (edges: list of pairs). Tutte gadget."""
    deg = Counter()
    for (u, v) in edges:
        deg[u] += 1; deg[v] += 1
    for v in nodes:
        if f.get(v, 0) < 0 or f.get(v, 0) > deg[v]:
            return False
    G = nx.Graph()
    inc = {v: [] for v in nodes}
    for j, (u, v) in enumerate(edges):
        inc[u].append(j); inc[v].append(j)
        G.add_edge(('o', u, j), ('o', v, j))
    for v in nodes:
        for j in inc[v]:
            G.add_node(('o', v, j))
            for i in range(deg[v] - f.get(v, 0)):
                G.add_edge(('i', v, i), ('o', v, j))
    return has_perfect_matching(G) if G.number_of_nodes() else True


def algo_perport(n, c, g, cap):
    """Per-port guard at effective cap `cap` (veto with cap C, or max-guard with cap min(t,C)), dose 1,
    2-port lessons: S has exact degrees g, every lesson with no port at `cap` is a writer."""
    if any(x > cap for x in g):
        return False
    forced = [T for T in c if all(g[p] < cap for p in T)]
    opt = [T for T in c if not all(g[p] < cap for p in T)]
    f = {p: g[p] for p in range(n)}
    for T in forced:
        for p in T:
            f[p] -= 1
    return f_factor(range(n), opt, f)


stats = Counter()
for trial in range(TRIALS):
    n = rng.randint(3, 7); m = rng.randint(2, 8)
    # A1
    c = [tuple(sorted(rng.sample(range(n), rng.randint(1, 2)))) for _ in range(m)]
    for C in (1, 2, 3):
        law = (1, C, 1, 'sum')
        F = finals_dp(law, n, c)
        for g in itertools.product(range(2), repeat=n):
            stats[('A1 t=1,k<=2 matching', algo_t1(n, c, g) == (g in F))] += 1
    # A2
    c = [tuple(sorted(rng.sample(range(n), 2))) for _ in range(m)]
    for (law, cap) in [((1, 1, 1, 'veto'), 1), ((1, 2, 1, 'veto'), 2), ((1, 3, 1, 'veto'), 3),
                       ((2, 2, 1, 'max'), 2), ((2, 3, 1, 'max'), 2), ((3, 3, 1, 'max'), 3)]:
        F = finals_dp(law, n, c)
        for g in itertools.product(range(cap + 1), repeat=n):
            stats[('A2 per-port guard k=2 f-factor', algo_perport(n, c, g, cap) == (g in F))] += 1

for k in sorted(stats, key=str):
    print(k, stats[k])
print('ALL PASS' if all(k[1] for k in stats) else 'FAILURES')
