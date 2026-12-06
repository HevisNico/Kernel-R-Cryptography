"""ILP attack with HiGHS (scipy.optimize.milp): x_j in {0,1}, each port covered exactly once. Also LP vertex check."""
import sys, random, time, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds, linprog
from scipy.sparse import lil_matrix
from planted import gen
d=int(sys.argv[1]); ns=[int(x) for x in sys.argv[2].split(",")]; reps=int(sys.argv[3]); tl=float(sys.argv[4])
rng=random.Random(11); nr=np.random.default_rng(3)
for n in ns:
    for r in range(reps):
        L=gen(n,d,rng); m=len(L)
        A=lil_matrix((n,m))
        for j,T in enumerate(L):
            for e in T: A[e,j]=1
        A=A.tocsr()
        c=nr.random(m)
        t0=time.time(); lp=linprog(c,A_eq=A,b_eq=np.ones(n),bounds=(0,1),method="highs"); tlp=time.time()-t0
        frac=np.sum((lp.x>1e-6)&(lp.x<1-1e-6)) if lp.status==0 else -1
        t0=time.time()
        res=milp(c,constraints=LinearConstraint(A,1,1),integrality=np.ones(m),bounds=Bounds(0,1),options={"time_limit":tl})
        t=time.time()-t0
        print(f"MILP d={d} n={n} rep={r}: status={res.status} ({'solved' if res.status==0 else 'time limit/other'}) {t:.1f}s ; LP fractional vars={frac} ({tlp:.2f}s)",flush=True)
