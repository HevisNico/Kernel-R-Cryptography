"""Does a U1 verdict (0/1 count condition infeasible) survive repetitions (Thudi's any-sequence notion)?
Same instance generator and honest epoch as after.py.
For sampled writers e: status of  sum_i c_i u_i = V, c_e = 0, c_i in {0..B}  for B = 1 and B = 3.
B=3 feasible while B=1 infeasible => the U1 certificate is not a proof of undeniability (it is only
necessary-condition evidence for the one-count notion). Usage: python3 -I repeat_scale.py n k s seed nw tlim      (measured: n = 300, s = 5, 6 writers, 10 s)"""
import sys, random, json, time, numpy as np
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from plant import data, sim
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import csr_matrix
n, k, s, sd, nw, tlim = (int(a) for a in sys.argv[1:7])
X, Y = data(n, k, s, sd); rg = random.Random(sd + 77)
order = list(range(n)); rg.shuffle(order); V, up = sim(order, X, Y, k)
W = [order[i] for i in range(n) if up[i]]
print(json.dumps(dict(n=n, k=k, s=s, seed=sd, updates=len(W), k_over_u=round(k / len(W), 2))), flush=True)
def status(e, B):
    ids = [i for i in range(n) if i != e]; r, c, v = [], [], []
    for j, i in enumerate(ids):
        for f in X[i]: r.append(f); c.append(j); v.append(Y[i])
    A = csr_matrix((v, (r, c)), shape=(k, len(ids)))
    res = milp(c=np.zeros(len(ids)), constraints=LinearConstraint(A, V, V), integrality=np.ones(len(ids)),
               bounds=Bounds(0, B), options={"time_limit": tlim})
    if res.x is not None: return "feasible", int(round(max(res.x)))
    return {2: "infeasible"}.get(res.status, "undecided"), None
for e in rg.sample(W, nw):
    s1 = status(e, 1); s3 = status(e, 3)
    print(json.dumps(dict(writer=e, B1=s1[0], B3=s3[0], B3_maxcount=s3[1])), flush=True)
