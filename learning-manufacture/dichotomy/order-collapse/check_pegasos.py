"""C2b checks for lean/Pegasos.lean, by exhaustive search in exact rationals.

Pegasos (no projection): step t >= 1 on a batch B of size b,
  w <- (1 - 1/t) w + (1/(lam t b)) * sum over (x, y) in B with y<w, x> < 1 of y x,  w = 0 before step 1.
Examples: x = a * 1_T, labels +1 (and +-1 for the order-free check).

(a) pegasos_invariant: after T steps, T*w = (1/(lam b)) * sum of all updates y x (any labels).
(b) pegasos_pads_iff_exactCover: with b featureless examples and T >= |W|, the weights
    (a/(lam b T)) 1_W are produced by exactly T steps iff the dataset contains an exact cover of W.
(c) pegasos_uniform_iff_exactCover: all examples of size s, b*s*T = |W|.
(d) pegasos_witness: with W added, the honest run reaches the weights.
"""
import itertools, random, sys
from fractions import Fraction as F
from collections import Counter

def peg_step(w, B, t, lam, a, b):
    viol = [(T, y) for (T, y) in B if y * a * sum(w[i] for i in T) < 1]
    w = [(1 - F(1, t)) * v for v in w]
    for T, y in viol:
        for i in T: w[i] += F(1) / (lam * t * b) * y * a
    return tuple(w), viol

def batches(data, b):
    return sorted(set(tuple(sorted(c)) for c in itertools.combinations(data, b)))

def reachable_in(n, data, T, lam, a, b, limit=60000):
    Bs = batches(data, b)
    level = {tuple([F(0)]*n)}
    for t in range(1, T + 1):
        nxt = set()
        for w in level:
            for B in Bs:
                nxt.add(peg_step(w, [(x, 1) for x in B], t, lam, a, b)[0])
                if len(nxt) > limit: return None
        level = nxt
    return level

def has_cover(W, lessons):
    real = [T for T in lessons if T]
    return any(sorted(p for T in sub for p in T) == sorted(W)
               for r in range(len(real) + 1) for sub in itertools.combinations(real, r))

def main(trials, seed):
    rng = random.Random(seed); st = Counter()
    # (a) order-free average, with labels
    for _ in range(trials):
        n = rng.randint(2, 5); b = rng.choice([1, 2, 3]); lam = rng.choice([F(1, 10), F(1), F(3)]); a = rng.choice([F(1), F(1, 2), F(2)])
        data = [(tuple(rng.sample(range(n), rng.randint(0, 3) if n >= 3 else 1)), rng.choice([1, -1])) for _ in range(6)]
        w = tuple([F(0)]*n); upd = [F(0)]*n; T = rng.randint(1, 6)
        for t in range(1, T + 1):
            B = rng.sample(data, b)
            w, viol = peg_step(w, B, t, lam, a, b)
            for x, y in viol:
                for i in x: upd[i] += y * a
        st["(a) runs"] += 1
        if any(T * w[i] != upd[i] / (lam * b) for i in range(n)): st["(a) MISMATCH"] += 1
    # (b), (c), (d)
    for _ in range(trials):
        b = rng.choice([1, 2, 3]); lam = rng.choice([F(1, 10), F(1), F(3)]); a = rng.choice([F(1), F(1, 2), F(2)])
        m = rng.randint(1, 6); n = m + 1; W = tuple(range(m))
        mode = rng.choice(["pads", "uniform"])
        if mode == "uniform":
            s = rng.choice([1, 2])
            if m % (b * s) != 0: continue
            T = m // (b * s)
            real = [tuple(sorted(rng.sample(range(n), s))) for _ in range(rng.randint(1, 5))]
            data = real
        else:
            T = m + rng.randint(0, 1)
            real = [tuple(sorted(rng.sample(range(n), min(n, rng.choice([1, 2, 3]))))) for _ in range(rng.randint(1, 5))]
            data = real + [()] * b
        R = reachable_in(n, data, T, lam, a, b)
        if R is None: st["skipped"] += 1; continue
        target = tuple([a / (lam * b * T)] * m + [F(0)])
        reach = target in R; cover = has_cover(W, real)
        st[mode + " instances"] += 1; st[mode + " with cover"] += cover
        if reach != cover: st[mode + " MISMATCH"] += 1
        if mode == "pads":
            w = tuple([F(0)]*n)
            for t in range(1, T + 1):
                B = [(W, 1)] + [((), 1)] * (b - 1) if t == 1 else [((), 1)] * b
                w = peg_step(w, B, t, lam, a, b)[0]
            st["witness checked"] += 1
            if w != target: st["witness MISMATCH"] += 1
    for k in ["(a) MISMATCH", "pads MISMATCH", "uniform MISMATCH", "witness MISMATCH"]: st[k] += 0
    for k in sorted(st): print(f"{k}: {st[k]}")

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 500, 20261210)
