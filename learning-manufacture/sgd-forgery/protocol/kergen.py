"""Short {-1,0,1} relations of the update matrix by lattice reduction.

A forger who plans the run needs z in {-1,0,1}^n with sum_i z_i u_i = 0 and z_e = 1 (u_i = y_i x_i).
The embedding (e_i | W * u_i), W = 1000, is reduced with LLL (beta = 0) or BKZ-beta by ../sms/latred.c;
the reduced rows with zero second part are kernel vectors. Saves them to kernels/ and reports the
kernel dimension, the Gaussian heuristic, the shortest vectors found, how many are {-1,0,1}, and how
many examples they cover.

Build the reducer once:  cc -O2 -o latred ../sms/latred.c -lm
Usage: python3 -I kergen.py n k s seed beta"""
import sys, os, subprocess, math, json
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from plant import data, kernel_path

n, k, s, sd, beta = (int(a) for a in sys.argv[1:6])
X, Y = data(n, k, s, sd)
U = np.zeros((n, k), dtype=np.int64)
for i, (x, y) in enumerate(zip(X, Y)): U[i, list(x)] = y
W = 1000
rows = [list(np.eye(n, dtype=np.int64)[i]) + list(W * U[i]) for i in range(n)]
inp = f"{n} {n + k}\n" + "\n".join(" ".join(map(str, r)) for r in rows) + "\n"
p = subprocess.run(["./latred", str(beta)], input=inp, capture_output=True, text=True, timeout=6000)
L = p.stdout.split("\n"); nn, mm = map(int, L[0].split())
R = np.array([list(map(int, l.split())) for l in L[1:1 + nn]])
ker = [r[:n] for r in R if not np.any(r[n:])]
d = n - np.linalg.matrix_rank(U.astype(float))
K = np.array(ker, dtype=float)
sign, logdet = np.linalg.slogdet(K @ K.T) if len(ker) == d else (0, float('nan'))
gh = math.sqrt(d / (2 * math.pi * math.e)) * math.exp(logdet / (2 * d)) if len(ker) == d else float('nan')
norms = sorted(float(np.dot(z, z)) for z in ker)
pm1 = [z for z in ker if np.all(np.abs(z) <= 1)]
cov = set(i for z in pm1 for i in np.nonzero(z)[0])
os.makedirs(os.path.dirname(kernel_path(n, k, s, sd, beta)), exist_ok=True)
np.savez_compressed(kernel_path(n, k, s, sd, beta), ker=np.array(ker, dtype=np.int8))
print(json.dumps(dict(n=n, k=k, s=s, seed=sd, beta=beta, kernel_dim=int(d), found=len(ker),
      gh_norm2=round(gh * gh, 1), min_norm2=norms[0] if norms else None,
      median_norm2=norms[len(norms) // 2] if norms else None, pm1_vectors=len(pm1),
      pm1_min_support=min((int(np.count_nonzero(z)) for z in pm1), default=None),
      examples_coverable=len(cov))), flush=True)
