"""Frozen lessons of the lived cover on planted maj5 instances (exact enumeration).

Model (as in lean/PresenceTypical.lean): m = round(Delta*n) independent uniform injective 5-scopes
S_j on n variables, a uniform hidden x*, and the planted target y_j = maj5(x*_{S_j}). The
indicator-gadget curriculum E(S, y) is lived honestly by the exact cover of x*: one variable
lesson per variable (A_v or B_v) and one constraint lesson L_{j, x*|S_j} per constraint, n + m
lessons in all. A lesson of that cover is frozen when every solution of the instance selects it:
a variable lesson iff every solution agrees with x* at v, a constraint lesson iff every solution
agrees with x* on the whole scope S_j. Frozen lessons are exactly the undeniable lessons of the
cover (`undeniable_iff_frozen`); for these, `presence_typical_random` gives the Res(⊕) bound.

All 2^n assignments are filtered constraint by constraint, so the solution set is exact.
Run: python3 frozen_lessons.py > frozen_lessons.txt  (seeds from (n, Delta, trial)).
"""
import random
import numpy as np

def instance(n, delta, rng):
    m = int(round(delta * n))
    scopes = [rng.sample(range(n), 5) for _ in range(m)]
    xs = [rng.randrange(2) for _ in range(n)]
    y = [int(sum(xs[v] for v in sc) >= 3) for sc in scopes]
    return scopes, xs, y

def solutions(n, scopes, y):
    sol = np.arange(2 ** n, dtype=np.uint32)
    for sc, yj in zip(scopes, y):
        s = np.zeros(sol.shape, dtype=np.uint8)
        for v in sc:
            s += ((sol >> np.uint32(v)) & np.uint32(1)).astype(np.uint8)
        sol = sol[(s >= 3) == bool(yj)]
    return sol

def cell(n, delta, trials):
    tot_var = tot_con = fr_var = fr_con = unique = 0
    nsol = []
    for t in range(trials):
        rng = random.Random(f"{n},{delta},{t}")
        scopes, xs, y = instance(n, delta, rng)
        sol = solutions(n, scopes, y)
        nsol.append(len(sol))
        if len(sol) == 1:
            unique += 1
        frozen = []
        for v in range(n):
            bits = (sol >> np.uint32(v)) & np.uint32(1)
            frozen.append(bool(np.all(bits == xs[v])))
        tot_var += n
        tot_con += len(scopes)
        fr_var += sum(frozen)
        fr_con += sum(1 for sc in scopes if all(frozen[v] for v in sc))
    med = sorted(nsol)[len(nsol) // 2]
    return tot_var, fr_var, tot_con, fr_con, unique, med

def main():
    print("n   Delta  trials  var lessons  frozen  constraint lessons  frozen  "
          "cover lessons  frozen  frozen %  unique-solution instances  median #solutions")
    for n, trials in ((16, 200), (20, 100), (24, 40)):
        for delta in (1.0, 1.5, 2.0, 3.0, 4.0):
            tv, fv, tc, fc, u, med = cell(n, delta, trials)
            pct = 100.0 * (fv + fc) / (tv + tc)
            print(f"{n:<3} {delta:<6} {trials:<7} {tv:<12} {fv:<7} {tc:<19} {fc:<7} "
                  f"{tv + tc:<14} {fv + fc:<7} {pct:<9.1f} {u:<26} {med}", flush=True)

if __name__ == "__main__":
    main()
