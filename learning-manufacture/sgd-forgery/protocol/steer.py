"""Energy-steered planting (free order).

(1) Exact all-update orderability by BFS over subsets, pruned by the order-free energy bound
     <w, T_R> + E(R) <= 0,  E(R) = (|T_R|^2 - s|R|)/2   (necessary for completing from weights w).
(2) Energy steering: a common prefix p (examples outside the support, ascending <u,T>) chosen so that
     <w0,T> + max(E(S1),E(S2)) <= 0, then plant R1 = p+o1+c (full epoch, e updates), R2 = p+o2+c (e absent),
     certified by exact simulation (same notion as realise.py).
Runs on the first NREL relations of plant.candidates for n = 300, k = 75, s = 5, BKZ-20.
Usage: python3 -I steer.py seed [cap] [NREL]      (measured: cap 3000, NREL 40)"""
import sys, os, random, json, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from plant import data, candidates
n, k, s = 300, 75, 5; sd = int(sys.argv[1]); CAP = int(sys.argv[2]) if len(sys.argv) > 2 else 200000
X, Y = data(n, k, s, sd)
U = np.zeros((n, k), dtype=np.int64)
for i, (x, y) in enumerate(zip(X, Y)): U[i, list(x)] = y
def sim(seq):
    w = np.zeros(k, dtype=np.int64); up = []
    for i in seq:
        u = int(U[i] @ w) < 1
        if u: w = w + U[i]
        up.append(u)
    return w, up
def orderable(S, w0):
    S = list(S); F = w0 + U[S].sum(0)
    layer = {0: (w0.copy(), [])}; full = (1 << len(S)) - 1; exact = True
    for _ in range(len(S)):
        nxt = {}
        for m, (w, out) in layer.items():
            for j, i in enumerate(S):
                if m >> j & 1 or int(U[i] @ w) >= 1: continue
                m2 = m | 1 << j
                if m2 in nxt: continue
                w2 = w + U[i]; TR = F - w2; r = len(S) - bin(m2).count('1')
                if int(w2 @ TR) + (int(TR @ TR) - s * r) // 2 > 0: continue
                nxt[m2] = (w2, out + [i])
        if not nxt: return None, exact
        if len(nxt) > CAP:
            exact = False; keys = random.Random(len(nxt)).sample(list(nxt), CAP); nxt = {q: nxt[q] for q in keys}
        layer = nxt
    return layer[full][1], exact
C = candidates(n, k, s, sd, 20)
def E(S): T = U[S].sum(0); return (int(T @ T) - s * len(S)) // 2
rg = random.Random(sd)
stat = dict(relations=len(C), plain_ok=0, plain_refuted_exact=0, steered_ok=0, steered_refuted_exact=0)
good = []   # relations that plant
for zi, z in enumerate(C[:int(sys.argv[3]) if len(sys.argv) > 3 else None]):
    S1 = [i for i in range(n) if z[i] == 1]; S2 = [i for i in range(n) if z[i] == -1]
    T = U[S1].sum(0); out = [i for i in range(n) if z[i] == 0]
    res = {}
    for mode in ('plain', 'steered'):
        p = []
        if mode == 'steered':
            need = max(E(S1), E(S2)); cs = sorted((int(U[i] @ T), i) for i in out if int(U[i] @ T) < 0)
            w0 = np.zeros(k, dtype=np.int64)
            for _, i in cs:
                if int(w0 @ T) + need <= -len(S1) // 2: break
                if int(U[i] @ w0) < 1: w0 = w0 + U[i]
                p.append(i)
        w0, _ = sim(p)
        o1, ex1 = orderable(S1, w0); o2, ex2 = (orderable(S2, w0) if o1 else (None, True))
        if o1 and o2:
            c = rg.sample(S2, len(S2)) + [i for i in out if i not in set(p)]
            R1 = p + o1 + c; R2 = p + o2 + c
            w1, u1 = sim(R1); w2, u2 = sim(R2)
            assert sorted(R1) == list(range(n))
            ok = np.array_equal(w1, w2) and all(u1[len(p):len(p) + len(o1)])
            if ok: stat[mode + '_ok'] += 1; res[mode] = S1
        elif ex1 and ex2: stat[mode + '_refuted_exact'] += 1
    if res: good.append((z, res))
    print(json.dumps(dict(rel=zi, sizes=(len(S1), len(S2)), E=(E(S1), E(S2)), planted=sorted(res))), flush=True)
# examples deniable on demand: e in S1 of a planting relation (either sign of z works by symmetry: e in S2 -> swap)
cov = {m: set() for m in ('plain', 'steered')}
for z, res in good:
    for m in res:
        cov[m] |= set(i for i in range(n) if z[i] != 0)
cov['steered'] |= cov['plain']
print(json.dumps(dict(seed=sd, cap=CAP, **stat, examples_plain=len(cov['plain']), examples_plain_or_steered=len(cov['steered']))), flush=True)
