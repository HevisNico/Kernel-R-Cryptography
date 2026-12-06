"""Solve one planted instance (d, n, seed) with CaDiCaL or HiGHS; print solved time. Killed externally on time-out."""
import sys, time, random, numpy as np
sys.path.insert(0, __import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)), ".."))
from planted import gen
d, n, seed, how = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
L = gen(n, d, random.Random(seed)); t0 = time.time()
if how == "sat":
    from pysat.solvers import Cadical153
    inc = [[] for _ in range(n)]
    for j, T in enumerate(L):
        for e in T: inc[e].append(j + 1)
    s = Cadical153()
    for lst in inc:
        s.add_clause(lst)
        for a in range(len(lst)):
            for b in range(a + 1, len(lst)): s.add_clause([-lst[a], -lst[b]])
    r = s.solve()
else:
    from scipy.optimize import milp, LinearConstraint, Bounds
    from scipy.sparse import lil_matrix
    A = lil_matrix((n, len(L)))
    for j, T in enumerate(L):
        for e in T: A[e, j] = 1
    res = milp(np.random.default_rng(seed).random(len(L)), constraints=LinearConstraint(A.tocsr(), 1, 1),
               integrality=np.ones(len(L)), bounds=Bounds(0, 1))
    r = res.status == 0
print(f"{how} d={d} n={n} seed={seed} solved={r} {time.time()-t0:.1f}s", flush=True)
