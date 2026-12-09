"""The 0/1 count condition is not necessary for any-sequence feasibility with labels +-1.
One exact counterexample: n=14, s=3, k=10, seed=2, writer e=3.
(1) brute force over all 2^13 subsets: no 0/1 subset of data-e sums to V;
(2) an explicit sequence without e, with a repetition, reaching V exactly (plant.sim), in which example 7 updates twice.
Usage: python3 -I counterexample.py"""
import sys, random, itertools, numpy as np
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from plant import data, sim
n, s, k, sd, e = 14, 3, 10, 2, 3
X, Y = data(n, k, s, sd); rg = random.Random(sd + 77); order = list(range(n)); rg.shuffle(order)
V, up = sim(order, X, Y, k); W = [order[j] for j in range(n) if up[j]]
assert e in W
U = np.zeros((n, k), dtype=int)
for i in range(n): U[i, list(X[i])] = Y[i]
ids = [i for i in range(n) if i != e]
hits = sum(1 for m in range(1 << 13) if np.array_equal(sum((U[ids[j]] for j in range(13) if m >> j & 1), np.zeros(k, int)), V))
print("V =", V.tolist(), "writers", W, "0/1 subsets of data-e reaching V:", hits)
for seq in itertools.permutations([6, 7, 7, 11]):
    w, u = sim(list(seq), X, Y, k)
    if all(u) and np.array_equal(w, V):
        print("sequence", seq, "all update, reaches V:", w.tolist()); break
for i in [3, 6, 7, 11]: print(i, X[i], Y[i])
