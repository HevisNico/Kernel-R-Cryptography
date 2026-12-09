"""B2 checks for lean/Perceptron.lean, by brute force, and a small deniability experiment.

Rosenblatt's rule: binary inputs (sets of active inputs), labels, threshold theta, learning rate eta;
predict 1 iff sum of active weights >= theta; missed positive: add eta on active inputs;
false positive: subtract eta.

(a) prun_positive: on positive examples, every order, weights = eta * (guarded state, t = theta/eta),
    with exact rationals (eta = 3/7).
(b) second_pass_idle: at theta = 1 a second pass in any order changes nothing; at theta = 2 it can.
(c) perceptron_deniable_witness_iff_exactCover, by exhaustive search.
(d) Experiment: share of training examples that are deniable (the final weights are reachable by
    some order of the other examples), positive-only data against data with negative examples.
"""
import itertools, random, sys
from fractions import Fraction as F

def pstep(w, x, y, theta, eta):
    s = sum(w[i] for i in x)
    if y and s < theta: return tuple(w[i] + eta if i in x else w[i] for i in range(len(w)))
    if not y and s >= theta: return tuple(w[i] - eta if i in x else w[i] for i in range(len(w)))
    return w

def prun(w, data, theta, eta):
    for x, y in data: w = pstep(w, x, y, theta, eta)
    return w

def guarded(n, order, t, C):
    g = [0]*n
    for T in order:
        if sum(g[p] for p in T) < t and any(g[p] < C for p in T):
            for p in T: g[p] = min(C, g[p] + 1)
    return tuple(g)

def reachable(n, data, theta, eta, target):
    zero = tuple([F(0)]*n) if isinstance(eta, F) else tuple([0]*n)
    return any(prun(zero, o, theta, eta) == target for o in itertools.permutations(data))

def main(trials, seed):
    rng = random.Random(seed)
    bad = 0
    for _ in range(trials):
        n = rng.randint(3, 6); t = rng.choice([1, 2, 3]); C = t + rng.choice([0, 1, 2])
        L = [frozenset(rng.sample(range(n), rng.choice([0, 1, 2, 3]))) for _ in range(rng.randint(1, 6))]
        eta = F(3, 7)
        for o in itertools.permutations(L):
            w = prun(tuple([F(0)]*n), [(x, True) for x in o], eta * t, eta)
            if w != tuple(eta * v for v in guarded(n, o, t, C)): bad += 1
    print(f"(a) perceptron = guarded learner on positive examples: {trials} training sets, every order, mismatches {bad}")
    bad = 0; moved = 0; tot2 = 0
    for _ in range(trials):
        n = rng.randint(3, 6)
        L = [frozenset(rng.sample(range(n), rng.choice([1, 2, 3]))) for _ in range(rng.randint(1, 5))]
        for theta in (1, 2):
            for o in itertools.permutations(L):
                w = prun(tuple([0]*n), [(x, True) for x in o], theta, 1)
                o2 = list(L); rng.shuffle(o2)
                w2 = prun(w, [(x, True) for x in o2], theta, 1)
                if theta == 1 and w2 != w: bad += 1
                if theta == 2: tot2 += 1; moved += w2 != w
    print(f"(b) second pass at theta = 1: mismatches {bad}; at theta = 2 the second pass changed the weights in {moved} of {tot2} runs")
    bad = 0; yes = 0
    for _ in range(trials):
        m = rng.randint(3, 8); W = frozenset(range(m))
        c0 = [frozenset(rng.sample(sorted(W), rng.choice([1, 2, 3]))) for _ in range(rng.randint(1, 6))]
        target = tuple([1]*m)
        honest = prun(tuple([0]*m), [(W, True)] + [(x, True) for x in c0], 1, 1) == target
        den = reachable(m, [(x, True) for x in c0], 1, 1, target)
        cover = any(sorted(p for T in sub for p in T) == sorted(W)
                    for r in range(len(c0)+1) for sub in itertools.combinations(c0, r))
        yes += cover
        if not honest or den != cover: bad += 1
    print(f"(c) witness gadget for the perceptron: {trials} training sets ({yes} with an exact cover), mismatches {bad}")

def experiment(reps, seed):
    rng = random.Random(seed)
    print("(d) deniable training examples, n = 9 inputs, 3 active inputs per example, single pass")
    print("    an example that made no update is always deniable (drop it), so the share counts updating examples")
    print("    theta  P  negatives  sets  updating examples  deniable  share")
    for theta in (1, 2):
        for P in (5, 7):
            for neg in (0.0, 0.3, 0.5):
                tot = den = 0
                for _ in range(reps):
                    xs = [frozenset(rng.sample(range(9), 3)) for _ in range(P)]
                    data = [(x, rng.random() >= neg) for x in xs]
                    rng.shuffle(data)
                    w = tuple([0]*9); upd = []
                    for x, y in data:
                        w2 = pstep(w, x, y, theta, 1); upd.append(w2 != w); w = w2
                    for j in range(P):
                        if not upd[j]: continue
                        tot += 1
                        den += reachable(9, data[:j] + data[j+1:], theta, 1, w)
                print(f"    {theta:<7}{P:<3}{neg:<11}{reps:<6}{tot:<19}{den:<10}{100*den/max(tot,1):.1f} %")

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 300, 20261208)
    experiment(int(sys.argv[2]) if len(sys.argv) > 2 else 100, 20261209)
