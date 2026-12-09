# half-weight(C_F) <=> BLP(F).  For maj5 BLP(F) <=> exists t in [0,1]^n: sum_{S_j} t >= 3 (y_j=1), <= 2 (y_j=0).
import sys, random, numpy as np
from scipy.optimize import linprog
def maj5_blp(n, m, rng):
    A = []; b = []
    for j in range(m):
        S = rng.sample(range(n), 5); y = rng.random() < 0.5; row = np.zeros(n); row[S] = 1
        if y: A.append(-row); b.append(-3)
        else: A.append(row); b.append(2)
    return linprog(np.zeros(n), A_ub=np.array(A), b_ub=np.array(b), bounds=(0, 1), method='highs').status == 0
rng = random.Random(1)
for n in (100, 400):
    print(n, [(D, sum(maj5_blp(n, int(D * n), rng) for _ in range(20))) for D in (0.2, 0.3, 0.4, 0.5, 0.6, 0.8, 1.0)], flush=True)
