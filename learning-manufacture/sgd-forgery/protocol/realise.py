"""Planted forgeries (free order) from reduced relations and sums of two, with a common prefix.

Candidates: the {-1,0,1} relations of plant.candidates (reduced vectors, and sums or differences of two
reduced vectors). For each covered example e and up to 8 relations through e:
   R1 = p + o1 + c   (a full epoch over all the data; e updates in o1)
   R2 = p + o2 + c   (examples of the data without e; S2 appears in o2 and again in c)
o1 (o2): an order of S1 = {z = +1} (S2 = {z = -1}) in which every member updates after the prefix p
(depth-first search, then a randomised greedy fallback for the empty prefix). Prefixes: empty, and the
opposite-label neighbours of the support. Every success is checked by exact simulation. The output also
counts the successes whose R2 makes some example update twice, and the number of such examples.
Usage: python3 -I realise.py n k s seed beta      (TGT=60: a fixed random sample of 60 covered examples)"""
import sys, os, json, random
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from plant import data, sim, all_update_order, candidates

n, k, s, sd, beta = (int(a) for a in sys.argv[1:6])
X, Y = data(n, k, s, sd)
U = np.zeros((n, k), dtype=np.int64)
for i, (x, y) in enumerate(zip(X, Y)): U[i, list(x)] = y
C = candidates(n, k, s, sd, beta)
rg = random.Random(sd + 9)


def order_all(S, w0, budget=4000):
    """DFS: an order of S in which every member updates, starting from weights w0."""
    S = list(S); nodes = [0]

    def rec(w, left, out):
        if not left: return out
        nodes[0] += 1
        if nodes[0] > budget: return None
        ok = [i for i in left if Y[i] * int(np.dot(np.abs(U[i]), w)) < 1]
        ok.sort(key=lambda i: -Y[i] * int(np.dot(np.abs(U[i]), w)))   # most endangered first
        for i in ok:
            r = rec(w + U[i], [j for j in left if j != i], out + [i])
            if r is not None: return r
        return None
    return rec(w0.copy(), S, [])


res = dict(candidates=len(C), coverable=0, planted=0, by_prefix={}, r2_with_repeated_update=0, r2_second_updates=0)
cov = sorted(set(i for z in C for i in np.nonzero(z)[0])); res["coverable"] = len(cov)
if int(os.environ.get('TGT', 0)):
    cov = random.Random(99).sample(cov, min(int(os.environ['TGT']), len(cov))); res["sampled"] = len(cov)
for e in cov:
    done = False
    for z in [z for z in C if z[e] != 0][:8]:
        z = z if z[e] > 0 else -z
        S1 = [i for i in range(n) if z[i] == 1]; S2 = [i for i in range(n) if z[i] == -1]
        out = [i for i in range(n) if z[i] == 0]
        prefixes = {"empty": []}
        nb = [i for i in out if any(Y[i] != Y[j] and set(X[i]) & set(X[j]) for j in S1 + S2)]
        prefixes["opp_neighbours"] = rg.sample(nb, len(nb))
        for name, p in prefixes.items():
            w0, _ = sim(p, X, Y, k)
            o1 = order_all(S1, w0); o2 = order_all(S2, w0) if o1 is not None else None
            if (o1 is None or o2 is None) and name == "empty":
                o1 = all_update_order(S1, X, Y, k, rg, 300); o2 = all_update_order(S2, X, Y, k, rg, 300) if o1 else None
            if o1 is None or o2 is None: continue
            c = rg.sample(S2, len(S2)) + rg.sample([i for i in out if i not in set(p)], len(out) - len(set(p)))
            R1 = p + o1 + c; R2 = p + o2 + c
            w1, u1 = sim(R1, X, Y, k); w2, u2 = sim(R2, X, Y, k)
            assert sorted(R1) == list(range(n)) and e not in R2
            if np.array_equal(w1, w2) and u1[len(p) + o1.index(e)]:
                res["planted"] += 1; res["by_prefix"][name] = res["by_prefix"].get(name, 0) + 1; done = True
                cnt = {}; w = np.zeros(k, dtype=np.int64)          # update multiplicities in R2
                for i in R2:
                    if Y[i] * w[list(X[i])].sum() < 1: w[list(X[i])] += Y[i]; cnt[i] = cnt.get(i, 0) + 1
                res["r2_with_repeated_update"] += max(cnt.values()) > 1
                res["r2_second_updates"] += sum(1 for v in cnt.values() if v > 1)
                break
        if done: break
print(json.dumps(dict(n=n, k=k, s=s, seed=sd, beta=beta, **res)), flush=True)
