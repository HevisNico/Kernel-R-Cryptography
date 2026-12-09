"""Degree-one receipts of presence on natural keys.

Natural t = 1 learner (as in natural/deniability.py): k = c*n distinct random 3-sets on n ports, a
random lived order, greedy packing P with union W. A decoy is a curriculum lesson inside W that is
not in P. A lived lesson T has a degree-one receipt (lean/SwitchFree.lean, `mem_of_degree_one`)
iff one of its ports lies in no decoy: T is then the only curriculum lesson inside W through that
port, so T is in every lived secret of W.

Prediction: with delta = (#decoys)/|W|, a port of W lies in Poisson(3*delta) decoys, so the
fraction of lived lessons with a receipt is 1 - (1 - exp(-3*delta))^3.
Run: python3 degree_one.py > degree_one.txt  (seeds from (n, c)).
"""
import math, random

def instance(n, c, rng):
    k = int(round(c * n)); L = set()
    while len(L) < k: L.add(tuple(sorted(rng.sample(range(n), 3))))
    L = list(L); order = L[:]; rng.shuffle(order)
    W = set(); P = []
    for T in order:
        if not W.intersection(T): P.append(T); W.update(T)
    Pset = set(P)
    decoys = [T for T in L if W.issuperset(T) and T not in Pset]
    return W, P, decoys

def cell(n, c, reps):
    rng = random.Random(f"{n},{c}")
    lived = receipts = 0; dsum = 0.0; pred = 0.0
    for _ in range(reps):
        W, P, decoys = instance(n, c, rng)
        deg = {}
        for T in decoys:
            for u in T: deg[u] = deg.get(u, 0) + 1
        r = sum(1 for T in P if any(deg.get(u, 0) == 0 for u in T))
        lived += len(P); receipts += r
        d = len(decoys) / len(W); dsum += d
        pred += len(P) * (1 - (1 - math.exp(-3 * d)) ** 3)
    return lived, receipts, dsum / reps, pred

def main():
    print("n     c     keys  lived lessons  with receipt  measured %  predicted %  mean delta")
    for n in (300, 1000, 3000):
        reps = {300: 200, 1000: 60, 3000: 20}[n]
        for c in (2.5, 3.0, 3.2, 3.35, 3.5, 4.0):
            lived, rec, d, pred = cell(n, c, reps)
            print(f"{n:<6}{c:<6}{reps:<6}{lived:<15}{rec:<14}{100*rec/lived:<12.2f}"
                  f"{100*pred/lived:<13.2f}{d:.3f}")

if __name__ == "__main__":
    main()
