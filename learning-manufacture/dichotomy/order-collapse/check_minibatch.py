"""C2' checks for lean/MinibatchSGD.lean: minibatch SGD on the hinge loss, by exhaustive search.

Model: mean reduction, learning rate eta, batch size b, feature value a, positive examples, no bias,
no regularisation; every example of a batch is read at the same weights. A batch is a sub-multiset
of the dataset of size b; batches may repeat across steps. Weights are explored exhaustively from
zero (positive examples only increase weights and stop below the margin, so the reachable set is
finite), in exact rationals.

(a) hinge_minibatch_pads_iff_exactCover: with b - 1 featureless examples, the weights
    (eta/b)*a*1_W are reachable iff the dataset contains an exact cover of W.
(b) hinge_minibatch_uniform_iff_exactCover: all examples of size s and b*s divides |W|.
(c) hinge_minibatch_witness: with W added, one honest step reaches the weights.
(e) With a bias input (lean/BiasSGD.lean): every example also activates a bias input of value c. In
    the uniform setting, with delta*c^2*|W| < 1 (delta = eta/b), the weights (eta/b)*a*1_W with bias
    (eta/b)*c*q, q = |W|/s, are reachable iff an exact cover exists.
(d) cover_of_brun, with no hypothesis: whenever the weights are reachable, an exact cover exists.
    Outside the hypotheses the converse can fail (a batch forces simultaneous writes); counted.
"""
import itertools, random, sys
from fractions import Fraction as F
from collections import Counter

def batches(data, b):
    """All sub-multisets of size b of the dataset (a list), as sorted tuples."""
    return sorted(set(tuple(sorted(c)) for c in itertools.combinations(data, b)))

def step(w, B, eta, b, a):
    delta = eta / b
    viol = [T for T in B if a * sum(w[i] for i in T) < 1]      # read at the same weights
    w = list(w)
    for T in viol:
        for i in T: w[i] += delta * a
    return tuple(w)

def reachable(n, data, eta, b, a, limit=20000):
    Bs = batches(data, b)
    start = tuple([F(0)]*n); seen = {start}; todo = [start]
    while todo:
        w = todo.pop()
        for B in Bs:
            w2 = step(w, B, eta, b, a)
            if w2 not in seen:
                seen.add(w2); todo.append(w2)
                if len(seen) > limit: return None
    return seen

def has_cover(W, lessons):
    real = [T for T in lessons if T]
    for r in range(len(real) + 1):
        for sub in itertools.combinations(real, r):
            if sorted(p for T in sub for p in T) == sorted(W): return True
    return False

def main(trials, seed):
    rng = random.Random(seed)
    stats = Counter()
    for _ in range(trials):
        b = rng.choice([1, 2, 3]); eta = rng.choice([F(1), F(1, 2), F(1, 10), F(3)]); a = rng.choice([F(1), F(1, 2), F(2)])
        m = rng.randint(2, 6); n = m + 1           # port m is outside W
        W = tuple(range(m))
        mode = rng.choice(["pads", "uniform", "uniform", "free"])
        if mode == "uniform":
            s = rng.choice([1, 2]); 
            if (m % (b * s)) != 0: mode = "free"
        if mode == "uniform":
            real = [tuple(sorted(rng.sample(range(n), s))) for _ in range(rng.randint(1, 5))]
            pads = 0
        else:
            real = [tuple(sorted(rng.sample(range(n), rng.choice([1, 2, 3])))) for _ in range(rng.randint(1, 5))]
            pads = b - 1 if mode == "pads" else rng.randint(0, max(0, b - 2))
        data = real + [()] * pads
        R = reachable(n, data, eta, b, a)
        if R is None: stats["skipped (too many states)"] += 1; continue
        target = tuple([eta / b * a] * m + [F(0)])
        reach = target in R
        cover = has_cover(W, real)
        key = mode
        stats[key + " instances"] += 1
        stats[key + " with cover"] += cover
        if mode == "free":
            # only the direction "reachable => exact cover" is claimed here (cover_of_brun)
            if reach and not cover: stats["free MISMATCH (reachable without a cover)"] += 1
            if cover and not reach: stats["free: cover but unreachable (allowed)"] += 1
        elif reach != cover: stats[key + " MISMATCH"] += 1
        # (c) honest witness: W plus b-1 featureless examples, one step
        if mode == "pads":
            w = step(tuple([F(0)]*n), [W] + [()] * (b - 1), eta, b, a)
            stats["witness checked"] += 1
            if w != target: stats["witness MISMATCH"] += 1
    for k in ["pads MISMATCH", "uniform MISMATCH", "witness MISMATCH", "free MISMATCH (reachable without a cover)"]:
        stats[k] += 0
    for k in sorted(stats): print(f"{k}: {stats[k]}")

def step_bias(w, B, eta, b, a, c, m):
    delta = eta / b
    viol = [T for T in B if a * sum(w[i] for i in T) + c * w[m] < 1]
    w = list(w)
    for T in viol:
        for i in T: w[i] += delta * a
        w[m] += delta * c
    return tuple(w)

def bias_check(trials, seed):
    import math
    rng = random.Random(seed); st = Counter()
    for _ in range(trials):
        b = rng.choice([1, 2, 3]); eta = rng.choice([F(1), F(1, 2), F(1, 10), F(3)]); a = rng.choice([F(1), F(1, 2), F(2)])
        s = rng.choice([1, 2]); m = rng.choice([x for x in range(2, 7) if x % (b * s) == 0] or [0])
        if m == 0: continue
        n = m + 2                                   # port m: bias; port m+1: outside W
        delta = eta / b; t = math.ceil(1 / (delta * a * a)); q = m // s
        c = F(1, 2)
        while delta * c * c * m >= 1: c /= 2
        real = [tuple(sorted(rng.sample([i for i in range(n) if i != m], s))) for _ in range(rng.randint(1, 5))]
        Bs = batches(real, b)
        start = tuple([F(0)]*n); seen = {start}; todo = [start]; over = False
        while todo and not over:
            w = todo.pop()
            for B in Bs:
                w2 = step_bias(w, B, eta, b, a, c, m)
                if w2 not in seen:
                    seen.add(w2); todo.append(w2)
                    if len(seen) > 20000: over = True; break
        if over: st["bias skipped"] += 1; continue
        target = tuple([delta * a] * m + [delta * c * q, F(0)])
        reach = target in seen; cover = has_cover(tuple(range(m)), real)
        st["bias instances"] += 1; st["bias with cover"] += cover
        if reach != cover: st["bias MISMATCH"] += 1
    st["bias MISMATCH"] += 0
    for k in sorted(st): print(f"{k}: {st[k]}")

if __name__ == "__main__":
    bias_check(int(sys.argv[2]) if len(sys.argv) > 2 else 400, 20261209)
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 600, 20261208)
