"""Check of the statement proved in lean/OrderDegeneracy.lean (`lived_iff`), by brute force.

For random small curricula and rules (t, C) with t <= C, dose 1, enumerate every order of the
curriculum, collect the lived (state, writer multiset) pairs, and compare with the closed form:
counts + nonempty writers + blocked non-writers + (t-1)-degeneracy, where degeneracy is checked
by its definition (every nonempty sub-family has a member of co-port degree < t), not by peeling.
"""
import itertools, random, sys
from collections import Counter

def run(order, n, t, C):
    g = [0]*n; S = []
    for T in order:
        if sum(g[p] for p in T) < t and any(g[p] < C for p in T):
            for p in T: g[p] = min(C, g[p]+1)
            S.append(T)
    return tuple(g), tuple(sorted(S))

def cnt(S, n):
    g = [0]*n
    for T in S:
        for p in T: g[p] += 1
    return tuple(g)

def degenerate(S, t):
    idx = range(len(S))
    for r in range(1, len(S)+1):
        for sub in itertools.combinations(idx, r):
            ok = False
            for i in sub:
                others = [S[j] for j in sub if j != i]
                deg = sum(len(set(S[i]) & set(U)) for U in others)
                if deg < t: ok = True; break
            if not ok: return False
    return True

def closed(L, n, t, C):
    out = set()
    k = len(L)
    for mask in range(1 << k):
        S = [L[i] for i in range(k) if mask >> i & 1]
        if any(len(T) == 0 for T in S): continue
        g = cnt(S, n)
        rest = [L[i] for i in range(k) if not mask >> i & 1]
        if any(sum(g[p] for p in T) < t and any(g[p] < C for p in T) for T in rest): continue
        if not degenerate(S, t): continue
        out.add((g, tuple(sorted(S))))
    return out

def main(trials, seed):
    rng = random.Random(seed); bad = 0; tot = 0; spurious_static = 0
    for it in range(trials):
        t = rng.choice([1, 2, 3]); C = rng.choice([c for c in (1, 2, 3) if c >= t])
        n = rng.randint(3, 7); k = rng.randint(1, 7); s = rng.choice([1, 2, 3])
        L = [tuple(sorted(rng.sample(range(n), min(s, n)))) for _ in range(k)]
        if rng.random() < 0.1: L[0] = ()
        lived = {run(o, n, t, C) for o in itertools.permutations(L)}
        cf = closed(L, n, t, C)
        tot += 1
        if lived != cf:
            bad += 1
            print("MISMATCH", t, C, n, L, lived ^ cf)
            if bad > 5: break
    print(f"instances {tot}, mismatches {bad}")

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 2000, 20261208)
