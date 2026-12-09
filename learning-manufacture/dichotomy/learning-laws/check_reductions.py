"""NP side: reductions checked exactly on small instances.
R1  X(k)C -> (k, t, C) with C >= 2, k >= max(3, t), any guard-sum law, dose 1:  target 1_W lived <=> exact cover.
    (and: the same embedding is NOT faithful at C = 1, t >= 2 -- that is the CHF/novelty line)
R2  Ham s-t path -> (k=2, t=2, C>=2): target 1 at s,t and 2 elsewhere (OrderHamilton.lean).
R3  bipartite Ham s-t path -> (k=2, t>=3, C>=t): side A gets t-2 preload gadgets per port.
Every YES answer is replayed: an order is rebuilt from the witness and run through the simulator.
"""
import random, itertools, sys
from collections import Counter
from law import *
from gadget import gadget_for, connected

rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 11)
TR = int(sys.argv[2]) if len(sys.argv) > 2 else 150
stats = Counter()


from common import replay, exact_cover


def ham_path(V, E, s, t):
    Es = {frozenset(e) for e in E}
    mid = [v for v in V if v not in (s, t)]
    for p in itertools.permutations(mid):
        P = (s,) + p + (t,)
        if all(frozenset((P[i], P[i + 1])) in Es for i in range(len(P) - 1)):
            return True
    return False


# ---------------- R1
for trial in range(TR):
    k = rng.choice([3, 4]); q = rng.randint(1, 2); n = k * q + rng.choice([0, 0, 1])
    W = set(range(n))
    fam = list({tuple(sorted(rng.sample(range(n), k))) for _ in range(rng.randint(2, 7))})
    truth = exact_cover(n, fam, W)
    g = (1,) * n
    for t in range(1, k + 1):
        for C in (2, 3):
            law = (t, C, 1, 'sum')
            F = finals_dp(law, n, fam)
            stats[('R1 XkC embedding C>=2, k>=t: lived<=>exact cover', (g in F) == truth)] += 1
        if t >= 2:
            F1 = finals_dp((t, 1, 1, 'sum'), n, fam)
            stats[('R1 (same embedding at C=1, t>=2 is faithful?)', (g in F1) == truth)] += 1

# ---------------- R2 / R3
def bip_instance():
    a = rng.randint(2, 4); b = rng.randint(max(1, a - 1), min(4, a + 1))
    A = ['a%d' % i for i in range(a)]; B = ['b%d' % i for i in range(b)]
    p = rng.uniform(0.45, 0.9)
    E = [(x, y) for x in A for y in B if rng.random() < p]
    V = A + B
    s, t = rng.sample(V, 2)
    return A, B, V, E, s, t


def build(t, A, B, E, s, tt, C):
    """Return (law, n, c, g) of the reduced instance."""
    ports = {}
    def P(x):
        if x not in ports:
            ports[x] = len(ports)
        return ports[x]
    lessons, target = [], {}
    for v in A + B:
        target[v] = (1 if v in (s, tt) else 2) + ((t - 2) if v in A else 0)
        P(v)
    for (x, y) in E:
        lessons.append(tuple(sorted((P(x), P(y)))))
    if t >= 3:
        K, r = gadget_for(t)
        deg = Counter()
        for e in K:
            deg[e[0]] += 1; deg[e[1]] += 1
        for v in A:
            for j in range(t - 2):
                tag = lambda z: ('G', v, j, z)
                for (x, y) in K:
                    lessons.append(tuple(sorted((P(tag(x)), P(tag(y))))))
                    target[tag(x)] = deg[x] + (1 if x == r else 0)
                    target[tag(y)] = deg[y] + (1 if y == r else 0)
                lessons.append(tuple(sorted((P(v), P(tag(r))))))
    n = len(ports)
    g = [0] * n
    for x, i in ports.items():
        g[i] = target[x]
    return (t, C, 1, 'sum'), n, lessons, tuple(g)


for trial in range(TR):
    A, B, V, E, s, tt = bip_instance()
    if not E:
        continue
    truth = ham_path(V, E, s, tt)
    stats[('Ham instances: yes' if truth else 'Ham instances: no', True)] += 1
    for t in (2, 3, 4, 5):
        for C in (t, t + 1):
            law, n, c, g = build(t, A, B, E, s, tt, C)
            S = lived_search(law, n, c, g)
            got = S is not None
            stats[('R%d t=%d C=%s: lived<=>Ham path' % (2 if t == 2 else 3, t, 't' if C == t else 't+1'), got == truth)] += 1
            if got:
                stats[('  replay of YES witnesses through simulator', replay(law, n, c, S, g))] += 1
    # R2 on non-bipartite graphs too
for trial in range(TR):
    nv = rng.randint(3, 6); V = list(range(nv))
    E = [e for e in itertools.combinations(V, 2) if rng.random() < 0.55]
    if not E:
        continue
    s, tt = rng.sample(V, 2)
    truth = ham_path(V, E, s, tt)
    law = (2, 2, 1, 'sum')
    g = tuple(1 if v in (s, tt) else 2 for v in V)
    F = finals_dp(law, nv, [tuple(e) for e in E]) if len(E) <= 12 else None
    if F is not None:
        stats[('R2 t=2 general graphs (brute force over all writer sets)', (g in F) == truth)] += 1

for k in sorted(stats, key=str):
    print(k, stats[k])
print('ALL REQUIRED PASS' if all(v for (name, v) in stats if not name.startswith('R1 (same')) else 'FAILURES')
