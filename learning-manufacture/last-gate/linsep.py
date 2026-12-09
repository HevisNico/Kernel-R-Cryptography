# For the instances kept by natpair.py (same seeds), test general depth-1 separators of the natural pair:
# (a) linear threshold [y.w > theta] with arbitrary y, theta (LP over all u in A);  (b) GF(3) linear map phi with
# phi(A) disjoint from phi([n]) - phi(A)  (brute force over a in GF(3)^n, only if n <= q3max).
import os
import sys, random, itertools
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from natpair import packings_unions, gf_solvable, lp_feasible
def thr_sep(n, U):
    U = list(U); k = len(U)
    X = np.array([[(u >> i) & 1 for i in range(n)] for u in U], dtype=float)
    # vars y (n), theta: y.u - theta <= -1 ;  -(y.(1-u)) + theta <= -1
    A1 = np.hstack([X, -np.ones((k, 1))]); A2 = np.hstack([-(1 - X), np.ones((k, 1))])
    r = linprog(np.zeros(n + 1), A_ub=np.vstack([A1, A2]), b_ub=-np.ones(2 * k), bounds=(None, None), method='highs')
    return r.status == 0
def gf3_sep(n, U):
    X = np.array([[(u >> i) & 1 for i in range(n)] for u in U], dtype=np.int64)
    for a in itertools.product(range(3), repeat=n):
        a = np.array(a); va = set((X @ a % 3).tolist()); c = int(a.sum() % 3)
        if not (va & {(c - v) % 3 for v in va}): return True
    return False
n, m, trials, dmin, seed, q3max = map(int, sys.argv[1:7])
rng = random.Random(seed); alltrip = list(itertools.combinations(range(n), 3)); st = dict(kept=0, thr=0, gf3=0)
for _ in range(trials):
    C = rng.sample(alltrip, m); deg = [0] * n
    for t in C:
        for v in t: deg[v] += 1
    if min(deg) < dmin: continue
    U = packings_unions(n, C)
    if (1 << n) - 1 in U or not lp_feasible(n, C) or not gf_solvable(n, C, 2) or not gf_solvable(n, C, 3): continue
    st['kept'] += 1
    if thr_sep(n, U): st['thr'] += 1
    if n <= q3max and gf3_sep(n, U): st['gf3'] += 1
print(f'n={n} m={m} seed={seed}:', st, flush=True)
