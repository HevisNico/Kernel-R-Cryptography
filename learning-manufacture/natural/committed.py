"""Committed order on kernel-R's natural learner: exact unlearning of a lived lesson, in place or not.

Learner (as in deniability.py and door.py): one guarded cell, threshold 1, cap 1; keys are k = c*n
distinct random 3-sets on n ports; one epoch in an order sigma committed before training. The body's state
is the set W of written ports.

Certificate: anyone recomputes W' = the state of the epoch over the keys without T, in the committed order
sigma (one replay, linear time), reads the body, and accepts iff the body's state is exactly W'.
There is no freedom for the prover: the target is unique.

For a lived lesson T:
  as-is      W' = W: removing T changes nothing (its ports are written by the cascade exactly as before);
  in place   W' contains W: the body reaches W' through its only door, by presenting 3-line lessons on the
             ports of W' - W (all 0, so each lesson writes); the trace of T is absorbed, the state is
             exactly the committed state without T;
  fresh      W' misses a port of W: gains never decrease, so no lesson can bring the body to W'; a fresh
             body must live the epoch without T.
Also reported: the cascade, i.e. how many lessons change fate (written <-> blocked) when T is removed.
Run: python3 committed.py > committed.txt
"""
import random, sys, time

def instance(n, c, rng):
    k = int(round(c * n)); L = set()
    while len(L) < k: L.add(tuple(sorted(rng.sample(range(n), 3))))
    L = list(L); order = L[:]; rng.shuffle(order)
    return order

def epoch(order, skip=None):
    W = set(); P = []
    for T in order:
        if T == skip: continue
        if not W.intersection(T): P.append(T); W.update(T)
    return W, P

def main():
    print("n    c     lived  as-is  in place  fresh body  cascade: lessons changing fate (median, max)  extra door lessons in place (median, max)")
    for n in (30, 60, 90, 120):
        for c in (2.0, 2.5, 3.0, 3.25, 3.5, 3.75, 4.0, 4.5, 5.0, 6.0):
            rng = random.Random(f"committed,{n},{c}")
            tot = asis = inplace = fresh = 0; casc = []; extra = []
            for _ in range(30):
                order = instance(n, c, rng); W, P = epoch(order)
                for T in P:
                    W2, P2 = epoch(order, skip=T); tot += 1
                    casc.append(len(set(P) ^ set(P2)) - 1)   # T itself leaves; count the others
                    if W2 == W: asis += 1; inplace += 1; extra.append(0)
                    elif W2 >= W: inplace += 1; extra.append((len(W2) - len(W)) // 3)
                    else: fresh += 1
            cs = sorted(casc); ex = sorted(extra)
            med = lambda s: s[len(s) // 2] if s else 0
            print(f"{n:<4} {c:<5} {tot:<6} {asis:<6} {inplace:<9} {fresh:<11} {med(cs)}, {cs[-1]:<44} {med(ex)}, {ex[-1] if ex else 0}")
            sys.stdout.flush()

if __name__ == "__main__":
    main()
