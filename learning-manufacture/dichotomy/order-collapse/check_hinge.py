"""C1 checks for lean/HingeSGD.lean, by brute force with exact rationals.

SGD on the hinge loss max(0, 1 - y<w, x>), batch size 1, learning rate eta, binary features,
no bias, no regularisation, subgradient 0 at the kink.
(a) hrun_positive: on positive examples, every order, weights = eta * guarded state, t = ceil(1/eta).
(b) hinge_deniable_witness_iff_exactCover (eta = 1).
(c) hinge_twoPort_iff_hamPath (eta = 1/2): weights reachable by some order iff Hamiltonian s-t path.
(d) hinge_anySequence_iff_exactCover (eta = 1): any sequence of examples of c0, with repetitions and
    of any length up to |c0| + 2, reaches the weights ind(W) iff c0 contains an exact cover of W.
"""
import itertools, math, random, sys
from fractions import Fraction as F

def hinge_sgd(n, data, eta):
    w = [F(0)]*n
    for x, y in data:
        if y * sum(w[i] for i in x) < 1:
            for i in x: w[i] += eta * y
    return tuple(w)

def guarded(n, order, t, C):
    g = [0]*n
    for T in order:
        if sum(g[p] for p in T) < t and any(g[p] < C for p in T):
            for p in T: g[p] = min(C, g[p] + 1)
    return tuple(g)

def main(trials, seed):
    rng = random.Random(seed)
    bad = tot = 0
    for _ in range(trials):
        n = rng.randint(3, 6)
        eta = rng.choice([F(1), F(2), F(1, 2), F(1, 3), F(2, 5), F(3, 4), F(1, 7), F(5, 3)])
        t = math.ceil(1 / eta); C = t + rng.choice([0, 1])
        L = [tuple(rng.sample(range(n), rng.choice([0, 1, 2, 3]))) for _ in range(rng.randint(1, 5))]
        for o in itertools.permutations(L):
            tot += 1
            if hinge_sgd(n, [(x, 1) for x in o], eta) != tuple(eta * v for v in guarded(n, o, t, C)):
                bad += 1
    print(f"(a) hinge SGD = eta * guarded state: {tot} orders, mismatches {bad}")
    bad = yes = 0
    for _ in range(trials):
        m = rng.randint(3, 8); W = tuple(range(m))
        c0 = [tuple(sorted(rng.sample(W, rng.choice([1, 2, 3])))) for _ in range(rng.randint(1, 6))]
        target = tuple([F(1)]*m)
        honest = hinge_sgd(m, [(W, 1)] + [(x, 1) for x in c0], F(1)) == target
        den = any(hinge_sgd(m, [(x, 1) for x in o], F(1)) == target for o in itertools.permutations(c0))
        cover = any(sorted(p for T in sub for p in T) == list(W)
                    for r in range(len(c0)+1) for sub in itertools.combinations(c0, r))
        yes += cover
        if not honest or den != cover: bad += 1
    print(f"(b) witness gadget, eta = 1: {trials} training sets ({yes} with an exact cover), mismatches {bad}")
    bad = yes = cnt = 0
    for _ in range(trials):
        n = rng.randint(3, 6)
        E = [e for e in itertools.combinations(range(n), 2) if rng.random() < 0.6]
        if not E or len(E) > 8: continue
        s, t = rng.sample(range(n), 2)
        target = tuple(F(1, 2) if v in (s, t) else F(1) for v in range(n))
        reach = any(hinge_sgd(n, [(x, 1) for x in o], F(1, 2)) == target for o in itertools.permutations(E))
        adj = set(E) | {(b, a) for a, b in E}
        ham = any(all((P[i], P[i+1]) in adj for i in range(n-1))
                  for mid in itertools.permutations([v for v in range(n) if v not in (s, t)])
                  for P in [(s,) + mid + (t,)])
        cnt += 1; yes += ham
        if reach != ham: bad += 1
    print(f"(c) eta = 1/2, two features per example: {cnt} graphs ({yes} with a Hamiltonian s-t path), mismatches {bad}")
    bad = yes = cnt = 0
    for _ in range(trials):
        m = rng.randint(2, 6); W = tuple(range(m))
        c0 = [tuple(sorted(rng.sample(range(m + 1), rng.choice([1, 2, 3])))) for _ in range(rng.randint(1, 4))]
        target = tuple([F(1)]*m + [F(0)])
        reach = any(hinge_sgd(m + 1, [(x, 1) for x in seq], F(1)) == target
                    for L in range(len(c0) + 3) for seq in itertools.product(c0, repeat=L))
        cover = any(sorted(p for T in sub for p in T) == list(W)
                    for r in range(len(c0)+1) for sub in itertools.combinations(c0, r))
        cnt += 1; yes += cover
        if reach != cover: bad += 1
    print(f"(d) any sequence with repetitions, eta = 1: {cnt} datasets ({yes} with an exact cover), mismatches {bad}")

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 300, 20261208)
