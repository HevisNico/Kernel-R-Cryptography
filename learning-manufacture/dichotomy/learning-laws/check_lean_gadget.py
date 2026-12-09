"""The preload gadgets of lean/LawGadget.lean, checked against the peel rule and the reduction.

gadget3 (t = 3): a double edge root-hub.  twoHub(m, a) (t = m + 3a + 2 >= 4, m = (t-2) mod 3):
hubs h1, h2 joined by m parallel edges, the root joined once to each hub, a connectors per hub,
each joined to its hub by a triple edge.
G1  stuck/release (gadget.check_gadget) for t = 3..15.
G2  the reduction of check_reductions.R3 with these gadgets: lived <=> Hamiltonian s-t path.
"""
import random, sys
from collections import Counter
import gadget as G
import itertools
from law import lived_search
from common import replay


def lean_gadget(t):
    if t == 3:
        return [('r', 'h1'), ('r', 'h1')], 'r'
    m, a = (t - 2) % 3, (t - 2) // 3
    K = [('h1', 'h2')] * m + [('r', 'h1'), ('r', 'h2')]
    for i in range(a):
        K += [('h1', ('c1', i))] * 3 + [('h2', ('c2', i))] * 3
    return K, 'r'


rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 13)


def ham_path(V, E, s, t):
    Es = {frozenset(e) for e in E}
    mid = [v for v in V if v not in (s, t)]
    for p in itertools.permutations(mid):
        P = (s,) + p + (t,)
        if all(frozenset((P[i], P[i + 1])) in Es for i in range(len(P) - 1)):
            return True
    return False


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
        K, r = lean_gadget(t)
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


if __name__ == '__main__':
    stats = Counter()
    for t in range(3, 16):
        K, r = lean_gadget(t)
        stats[('G1 stuck/release t=%d' % t, G.check_gadget(K, r, t))] += 1
    for trial in range(int(sys.argv[2]) if len(sys.argv) > 2 else 120):
        A, B, V, E, s, tt = bip_instance()
        if not E:
            continue
        truth = ham_path(V, E, s, tt)
        for t in (3, 4, 5, 6):
            law, n, c, g = build(t, A, B, E, s, tt, t)
            S = lived_search(law, n, c, g)
            stats[('G2 t=%d C=t: lived<=>Ham path' % t, (S is not None) == truth)] += 1
            if S is not None:
                stats[('  replay YES witnesses', replay(law, n, c, S, g))] += 1
    for k in sorted(stats, key=str):
        print(k, stats[k])
    print('ALL PASS' if all(v for (nm, v) in stats) else 'FAILURES')
