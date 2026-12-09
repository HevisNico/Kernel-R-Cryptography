"""Calibration of the lattice attack on planted multidimensional subset sums with the same structure
as the forgery problem: N sparse vectors c_i in {-1,0,1}^k (s nonzero entries, random signs), target
t = sum of a planted subset of size p. Reports how often LLL / BKZ recover a 0/1 solution."""
import random, sys, os, time, math
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lattice_attack import reduce, find

def trial(N, k, s, p, beta, rng, latred):
    C = np.zeros((N, k), dtype=np.int64)
    for i in range(N):
        for f in rng.sample(range(k), s): C[i, f] = rng.choice((-1, 1))
    S = rng.sample(range(N), p); t = C[S].sum(axis=0)
    W = int(math.ceil(2 * math.sqrt(N)))
    B = np.zeros((N + 1, N + k + 1), dtype=np.int64)
    B[:N, :N] = np.eye(N, dtype=np.int64); B[:N, N:N+k] = W * C; B[N, N:N+k] = -W * t; B[N, -1] = 1
    R = reduce(B.tolist(), beta, latred, 300)
    if R is None: return None
    x = find(R, N, k)
    return x is not None and np.array_equal(x @ C, t)

if __name__ == "__main__":
    latred = sys.argv[1]; rng = random.Random(11)
    print("| N | k | k/N | s | planted size | beta | solved |")
    print("|---|---|---|---|---|---|---|")
    for N in (150,):
        for kN in (0.1, 0.25, 0.5, 1.0):
            k = int(N * kN)
            for p in (5, 30):
                for beta in (0, 10):
                    res = [trial(N, k, 5, p, beta, rng, latred) for _ in range(6)]
                    print(f"| {N} | {k} | {kN} | 5 | {p} | {beta} | {sum(1 for x in res if x)} of {len(res)} |"); sys.stdout.flush()
