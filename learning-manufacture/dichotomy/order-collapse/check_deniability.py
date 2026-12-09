"""B1 checks: deniable lessons (lean/Deniability.lean), by brute force.

(a) Guarded learner, dose 1, t <= C: for every reachable state g and lesson T, decide by exact
    search over the orders of c - {T} whether g is reachable without T (deniable). Check
    deniable_of_nonwriter and lived_of_deniable against it.
(b) Unguarded learner: every order ends in min(C, cnt c) (runU_order_free).
(c) Witness gadget at t = 1: the witness lesson W is deniable at ind(W) iff the other lessons
    contain an exact cover of W (deniable_witness_iff_exactCover).
"""
import itertools, random, sys

def step(g, T, t, C, guarded=True):
    if guarded and not (sum(g[p] for p in T) < t and any(g[p] < C for p in T)):
        return g, False
    g = list(g)
    for p in T: g[p] = min(C, g[p] + 1)
    return tuple(g), True

def lived(L, n, t, C):
    """All (state, writer multiset) pairs over every order."""
    out = set()
    for o in itertools.permutations(range(len(L))):
        g = (0,)*n; W = []
        for i in o:
            g, w = step(g, L[i], t, C)
            if w: W.append(L[i])
        out.add((g, tuple(sorted(W))))
    return out

def main(trials, seed):
    rng = random.Random(seed)
    bad = 0; checked = 0; deniable_writer_only = 0
    for _ in range(trials):
        t = rng.choice([1, 2]); C = rng.choice([c for c in (1, 2, 3) if c >= t])
        n = rng.randint(3, 6); k = rng.randint(2, 6)
        L = [tuple(sorted(rng.sample(range(n), rng.choice([1, 2, 3])))) for _ in range(k)]
        full = lived(L, n, t, C)
        for j, T in enumerate(L):
            rest = L[:j] + L[j+1:]
            without = lived(rest, n, t, C)
            states_without = {g for g, _ in without}
            for g, S in full:
                checked += 1
                Sl = list(S)
                nonwriter = Sl.count(T) < L.count(T)
                den = g in states_without
                blocked = not (sum(g[p] for p in T) < t and any(g[p] < C for p in T))
                if nonwriter and not den: bad += 1; print("nonwriter not deniable", L, T, g, S)
                if den and blocked and not any(g2 == g and list(S2).count(T) < L.count(T) for g2, S2 in full):
                    bad += 1; print("deniable+blocked but writer in every past", L, T, g)
                if den and not nonwriter and not any(g2 == g and list(S2).count(T) < L.count(T) for g2, S2 in full):
                    deniable_writer_only += 1
    print(f"(a) guarded: {checked} (state, past, lesson) triples, mismatches {bad}; "
          f"deniable lessons that write in every lived past of the full curriculum: {deniable_writer_only}")
    bad = 0
    for _ in range(trials):
        C = rng.choice([1, 2, 3]); n = rng.randint(3, 6); k = rng.randint(1, 6)
        L = [tuple(sorted(rng.sample(range(n), rng.choice([1, 2, 3])))) for _ in range(k)]
        target = tuple(min(C, sum(p in T for T in L)) for p in range(n))
        for o in itertools.permutations(L):
            g = (0,)*n
            for T in o: g, _ = step(g, T, 99, C, guarded=False)
            if g != target: bad += 1
    print(f"(b) unguarded: {trials} curricula, every order, mismatches {bad}")
    bad = 0; yes = 0
    for _ in range(trials):
        m = rng.randint(3, 9); W = tuple(range(m)); C = rng.choice([1, 2])
        c0 = [tuple(sorted(rng.sample(W, rng.choice([1, 2, 3])))) for _ in range(rng.randint(1, 6))]
        ind = tuple([1]*m)
        L = [W] + c0
        den = ind in {g for g, _ in lived(c0, m, 1, C)}
        cover = any(sorted(p for T in sub for p in T) == list(W)
                    for r in range(len(c0)+1) for sub in itertools.combinations(c0, r))
        honest = any(g == ind and S == (W,) for g, S in lived(L, m, 1, C))
        yes += cover
        if den != cover or not honest: bad += 1; print("witness", W, c0, den, cover, honest)
    print(f"(c) witness gadget: {trials} curricula ({yes} with an exact cover), mismatches {bad}")

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 400, 20261208)
