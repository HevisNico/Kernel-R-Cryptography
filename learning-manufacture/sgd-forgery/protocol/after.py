"""After-the-fact game on the same instances: the 0/1 count condition of ../sms/ (HiGHS).
Honest random epoch, sampled writers e: is there a set S of the data without e with sum_S u = V?
Usage: python3 -I after.py n k s seed nwriters tlim"""
import sys, os, random, json, time
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from plant import data, sim
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import csr_matrix

n, k, s, sd, nw, tlim = (int(a) for a in sys.argv[1:7])
X, Y = data(n, k, s, sd); rg = random.Random(sd + 77)
order = list(range(n)); rg.shuffle(order); V, up = sim(order, X, Y, k)
W = [order[i] for i in range(n) if up[i]]
for e in rg.sample(W, nw):
    ids = [i for i in range(n) if i != e]; r, c, v = [], [], []
    for j, i in enumerate(ids):
        for f in X[i]: r.append(f); c.append(j); v.append(Y[i])
    A = csr_matrix((v, (r, c)), shape=(k, len(ids))); t0 = time.time()
    res = milp(c=np.zeros(len(ids)), constraints=LinearConstraint(A, V, V), integrality=np.ones(len(ids)),
               bounds=Bounds(0, 1), options={"time_limit": tlim})
    st = {0: "feasible", 2: "infeasible"}.get(res.status, "undecided") if not (res.status == 1 and res.x is not None) else "feasible"
    print(json.dumps(dict(n=n, k=k, s=s, seed=sd, writer=e, count_condition=st, s_=round(time.time() - t0, 1))), flush=True)
