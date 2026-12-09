"""Is the 0/1 count condition necessary for Thudi feasibility (any sequence, repetitions) when labels are +-1?
For each writer e of an honest random epoch (hinge, lr 1, model of plant.py), exhaustively:
  C01 = #S in {0,1}^(n-1) with sum = V           (the 0/1 count condition of ../sms/results.md)
  C02 = #c in {0,1,2}^(n-1) with sum c u = V, c not 0/1, realisable: some order of the multiset c in
        which every presentation updates (silent presentations never change w, so this is exact for
        histories whose counts are <= 2).
A writer with C01 = 0 (a U1 verdict under the 0/1 test) and a realisable c is a counterexample.
Usage: python3 -I repeat_census.py n s k1,k2,.. seed1,seed2,..      (measured: n = 18, s = 3 and 5, seeds 1-5)"""
import sys, random, itertools, json
from collections import defaultdict
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from plant import data, sim

def realisable(c, X, Y, k):
    items = [i for i in range(len(c)) for _ in range(c[i])]
    ids = sorted(set(items)); need = tuple(c[i] for i in ids)
    seen = set(); stack = [tuple(0 for _ in ids)]
    while stack:
        st = stack.pop()
        if st == need: return True
        w = [0] * k
        for j, i in enumerate(ids):
            if st[j]:
                for f in X[i]: w[f] += Y[i] * st[j]
        for j, i in enumerate(ids):
            if st[j] < need[j] and Y[i] * sum(w[f] for f in X[i]) < 1:
                ns = st[:j] + (st[j] + 1,) + st[j + 1:]
                if ns not in seen: seen.add(ns); stack.append(ns)
    return False

def run(n, s, k, sd):
    X, Y = data(n, k, s, sd)
    U = [[0] * k for _ in range(n)]
    for i in range(n):
        for f in X[i]: U[i][f] += Y[i]
    rg = random.Random(sd + 77); order = list(range(n)); rg.shuffle(order)
    V, up = sim(order, X, Y, k); V = tuple(map(int, V)); W = [order[j] for j in range(n) if up[j]]
    out = dict(n=n, s=s, k=k, seed=sd, writers=len(W), U1_by_01=0, U1_but_thudi_deniable=0, deniable_01=0, examples=[])
    for e in W:
        ids = [i for i in range(n) if i != e]; h = len(ids) // 2
        def halves(idx):
            d = defaultdict(list)
            for coef in itertools.product((0, 1, 2), repeat=len(idx)):
                sm = [0] * k
                for c, i in zip(coef, idx):
                    if c:
                        for f in X[i]: sm[f] += c * Y[i]
                d[tuple(sm)].append(coef)
            return d
        L = halves(ids[:h]); R = halves(ids[h:])
        c01 = 0; c2 = []
        for key, cl in L.items():
            need = tuple(V[f] - key[f] for f in range(k))
            for cr in R.get(need, []):
                for cc in cl:
                    c = cc + cr
                    if max(c) <= 1: c01 += 1
                    else: c2.append(c)
        if c01: out["deniable_01"] += 1; continue
        out["U1_by_01"] += 1
        for c in c2:
            full = [0] * n
            for j, i in enumerate(ids): full[i] = c[j]
            if realisable(full, X, Y, k):
                out["U1_but_thudi_deniable"] += 1
                if len(out["examples"]) < 2: out["examples"].append(dict(e=e, counts={i: full[i] for i in range(n) if full[i]}))
                break
    return out

if __name__ == "__main__":
    n, s = int(sys.argv[1]), int(sys.argv[2])
    for k in [int(x) for x in sys.argv[3].split(',')]:
        for sd in [int(x) for x in sys.argv[4].split(',')]:
            print(json.dumps(run(n, s, k, sd)), flush=True)
