"""Private data: can the owner of a lesson check that the body never learned it, without the dataset?

Learner as in committed.py (one guarded cell, threshold 1, cap 1, keys = c*n random 3-sets on n ports,
one epoch in a committed order). Writing a lesson sets every one of its ports to 1, and gains never
decrease. Hence, for every history and every later state: if T was ever written, every port of T is 1.
Contrapositive, the owner's check: read only the ports of T; if one of them is 0, this body has never
written T, whatever its history, its order or its data. Irreversibility makes the check sound; no dataset,
no order, no key and no proof system are needed, and the owner reads three bits.

Completeness: after an honest unlearning (a fresh body living the epoch without T in the committed order,
state W'), does W' leave a port of T at 0? If every port of T is written by other lessons, the check is
inconclusive (not false). Reported: fraction of lived lessons for which the check certifies, and the same
with one private tag port per lesson (a line that only this lesson carries).
Run: python3 private_check.py > private_check.txt
"""
import random, sys

def instance(n, c, rng, tags=False):
    k = int(round(c * n)); L = set()
    while len(L) < k: L.add(tuple(sorted(rng.sample(range(n), 3))))
    L = list(L)
    if tags: L = [T + (n + j,) for j, T in enumerate(L)]     # port n + j is carried by lesson j only
    order = L[:]; rng.shuffle(order)
    return order

def epoch(order, skip=None):
    W = set(); P = []
    for T in order:
        if T == skip: continue
        if not W.intersection(T): P.append(T); W.update(T)
    return W, P

def main():
    print("n    c     lived  check certifies after honest unlearning  (with a private tag port)  zero ports of T in W' (0/1/2/3)")
    for n in (30, 60, 90, 120):
        for c in (2.0, 3.0, 4.0, 5.0, 6.0):
            rng = random.Random(f"private,{n},{c}")
            tot = cert = 0; hist = [0, 0, 0, 0]
            for _ in range(30):
                order = instance(n, c, rng); W, P = epoch(order)
                for T in P:
                    W2, _ = epoch(order, skip=T); z = sum(1 for p in T if p not in W2)
                    assert all(p in W for p in T)            # soundness on the honest body: T lived, all ports 1
                    tot += 1; cert += z > 0; hist[z] += 1
            rng = random.Random(f"private-tag,{n},{c}"); tt = tc = 0
            for _ in range(10):
                order = instance(n, c, rng, tags=True); W, P = epoch(order)
                for T in P:
                    W2, _ = epoch(order, skip=T); tt += 1; tc += any(p not in W2 for p in T)
            print(f"{n:<4} {c:<5} {tot:<6} {cert} ({100*cert/tot:.1f} %){'':<26} {tc}/{tt} ({100*tc/tt:.0f} %){'':<14} {hist}")
            sys.stdout.flush()

if __name__ == "__main__":
    main()
