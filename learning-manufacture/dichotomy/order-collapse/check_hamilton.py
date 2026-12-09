"""A2 check: with 2-port lessons, t = 2 and C >= 2, the public state "2 inside, 1 at s and t"
is reachable from the curriculum E(H) iff H has a Hamiltonian s-t path.

Reachability is decided by exact simulation (search over every order, as sets of
(lessons already presented, state)), not through the D1 characterisation.
Hamiltonian paths are decided by brute force over vertex orders.
Also checks t = 1 against perfect matching of the support plus blocking.
"""
import itertools, random, sys

def reachable_states(n, L, t, C):
    m = len(L)
    frontier = {(0, (0,)*n)}
    for _ in range(m):
        nxt = set()
        for used, g in frontier:
            for i in range(m):
                if used >> i & 1: continue
                T = L[i]
                if sum(g[p] for p in T) < t and any(g[p] < C for p in T):
                    g2 = list(g)
                    for p in T: g2[p] = min(C, g2[p] + 1)
                    g2 = tuple(g2)
                else:
                    g2 = g
                nxt.add((used | 1 << i, g2))
        frontier = nxt
    return {g for _, g in frontier}

def ham_path(n, E, s, t):
    adj = set(E) | {(b, a) for a, b in E}
    for mid in itertools.permutations([v for v in range(n) if v not in (s, t)]):
        P = (s,) + mid + (t,)
        if all((P[i], P[i+1]) in adj for i in range(n-1)): return True
    return False

def perfect_matching_blocked(n, E, g):
    W = [v for v in range(n) if g[v] == 1]
    if any(g[a] == 0 and g[b] == 0 for a, b in E): return False   # an unblocked edge
    inside = [e for e in E if g[e[0]] == 1 and g[e[1]] == 1]
    for r in range(len(inside)+1):
        for M in itertools.combinations(inside, r):
            cov = [0]*n
            for a, b in M: cov[a] += 1; cov[b] += 1
            if all(cov[v] == g[v] for v in range(n)): return True
    return False

def main(trials, seed):
    rng = random.Random(seed); bad = 0; yes = no = 0; bad1 = 0
    for _ in range(trials):
        n = rng.randint(3, 7)
        pairs = list(itertools.combinations(range(n), 2))
        p = rng.uniform(0.25, 0.8)
        E = [e for e in pairs if rng.random() < p]
        if not E or len(E) > 11: continue
        s, t = rng.sample(range(n), 2)
        g = tuple(1 if v in (s, t) else 2 for v in range(n))
        C = rng.choice([2, 3])
        lhs = g in reachable_states(n, E, 2, C)
        rhs = ham_path(n, E, s, t)
        yes += rhs; no += not rhs
        if lhs != rhs:
            bad += 1; print("MISMATCH t=2", n, E, s, t, C, lhs, rhs)
        # t = 1: every reachable state is a perfect matching of its support with every edge blocked
        R1 = reachable_states(n, E, 1, rng.choice([1, 2]))
        for g1 in itertools.product([0, 1], repeat=n):
            if (g1 in R1) != perfect_matching_blocked(n, E, g1):
                bad1 += 1; print("MISMATCH t=1", n, E, g1)
    print(f"t=2: {yes+no} instances ({yes} with a Hamiltonian s-t path, {no} without), mismatches {bad}")
    print(f"t=1: states checked on the same graphs, mismatches {bad1}")

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 1500, 20261208)
