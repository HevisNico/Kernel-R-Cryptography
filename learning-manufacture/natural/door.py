"""The single door on kernel-R's natural learner: can a lived lesson's trace be removed by more learning?

Learner (as in deniability.py): one guarded cell, threshold 1, cap 1; keys are k = c*n distinct random
3-sets on n ports; one epoch in a random order. A lesson writes iff all its ports are 0, and then sets them
to 1. The body's state is the set W of written ports (the union of the lived lessons P). Gains only grow.

Certificate checked by anyone: read the body's state S; the prover shows an epoch over the keys without T
(every key presented once, in an order of its choice); accept iff the replay ends in S.

For a lived lesson T:
  as-is     the body passes without any change: W has an exact cover by keys inside W other than T
            (lean/Deniability.lean; every key meets W, so the other keys are blocked);
  door      the body can be brought to a passing state through its only door, by presenting more
            3-line lessons (each writes iff its ports are all 0): some keys other than T, pairwise
            disjoint, have a union S' containing W. The new lessons write S' minus W, three ports at a
            time; every key meets W, hence S', so an epoch presenting that packing first ends in S'.
            The resulting state is the state of an epoch without T: the model has unlearned T exactly,
            in place, with |S' - W| / 3 extra lessons.
Both are decided exactly by an integer program (HiGHS); a time-out is reported.
Run: python3 door.py > door.txt
"""
import random, sys, time
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import csr_matrix

def instance(n, c, rng):
    k = int(round(c * n)); L = set()
    while len(L) < k: L.add(tuple(sorted(rng.sample(range(n), 3))))
    L = list(L); order = L[:]; rng.shuffle(order)
    W = set(); P = []
    for T in order:
        if not W.intersection(T): P.append(T); W.update(T)
    return L, W, P

def packing(n, keys, W, exact, tlim=60):
    """Pairwise-disjoint keys covering every port of W once; ports outside W: none (exact) or at most once.
    Objective: fewest keys outside W."""
    if not keys: return (not W), 0
    rows, cols = [], []
    for j, T in enumerate(keys):
        for p in T: rows.append(p); cols.append(j)
    A = csr_matrix((np.ones(len(rows)), (rows, cols)), shape=(n, len(keys)))
    lo = np.array([1.0 if p in W else 0.0 for p in range(n)])
    hi = np.array([1.0 if p in W else (0.0 if exact else 1.0) for p in range(n)])
    cost = np.array([0.0 if W.issuperset(T) else 1.0 for T in keys])
    res = milp(c=cost, constraints=LinearConstraint(A, lo, hi), integrality=np.ones(len(keys)),
               bounds=Bounds(0, 1), options={"time_limit": tlim})
    if res.x is not None and res.status in (0, 1):
        S = [keys[j] for j in range(len(keys)) if res.x[j] > 0.5]
        U = set(p for T in S for p in T)
        assert U >= W and len(U) == 3 * len(S)
        return True, (len(U) - len(W)) // 3
    return (False, None) if res.status == 2 else (None, None)

def main():
    print("n    c     keys  lived  as-is passes  door: unlearned in place  needs a fresh body  time-outs  extra lessons (median, max)  sec")
    for n in (30, 60, 90):
        for c in (2.0, 2.5, 3.0, 3.25, 3.5, 3.75, 4.0, 4.5, 5.0, 6.0):
            rng = random.Random(f"door,{n},{c}"); t0 = time.time()
            tot = asis = door = fresh = to = 0; extra = []
            for _ in range(10):
                L, W, P = instance(n, c, rng)
                for T in P:
                    others = [S for S in L if S != T]; tot += 1
                    a, _ = packing(n, [S for S in others if W.issuperset(S)], W, exact=True)
                    if a: asis += 1; door += 1; extra.append(0); continue
                    d, x = packing(n, others, W, exact=False)
                    if d is None: to += 1
                    elif d: door += 1; extra.append(x)
                    else: fresh += 1
            ex = sorted(extra); med = ex[len(ex) // 2] if ex else 0; mx = ex[-1] if ex else 0
            print(f"{n:<4} {c:<5} {int(round(c*n)):<5} {tot:<6} {asis:<13} {door:<25} {fresh:<19} {to:<10} {med}, {mx:<26} {time.time()-t0:.1f}")
            sys.stdout.flush()

if __name__ == "__main__":
    main()
