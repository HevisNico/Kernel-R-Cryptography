"""Pair energy of the two halves of a planned relation.  For hinge SGD lr 1 on binary x (integer weights), along ANY order of
an all-update run of S from w0:  sum_j <w_{j-1}, u_j> = <w0,T> + E(S),  E(S)=sum_{i<j in S}<u_i,u_j>, T=sum_S u.
Each term is <= 0 (integer < 1), so  <w0,T> + E(S) <= 0  is NECESSARY (order-free).  Here we test, on the
{-1,0,1} relations of plant.candidates (n = 300, k = 75, s = 5, BKZ-20), how sharply E <= 0 (w0=0) predicts all-update orderability.
Usage: python3 -I energy.py seed"""
import sys, os, random, json, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from plant import data, candidates
n, k, s = 300, 75, 5; sd = int(sys.argv[1])
X, Y = data(n, k, s, sd)
U = np.zeros((n, k), dtype=np.int64)
for i, (x, y) in enumerate(zip(X, Y)): U[i, list(x)] = y
G = U @ U.T
def E(S): S = list(S); return int((G[np.ix_(S, S)].sum() - s * len(S)) // 2)
def order_all(S, w0, budget=20000):
    nodes = [0]
    def rec(w, left, out):
        if not left: return out
        nodes[0] += 1
        if nodes[0] > budget: return 'budget'
        ok = [i for i in left if int(U[i] @ w) < 1]
        ok.sort(key=lambda i: -int(U[i] @ w))
        for i in ok:
            r = rec(w + U[i], [j for j in left if j != i], out + [i])
            if r is not None: return r
        return None
    return rec(w0.copy(), list(S), [])
C = candidates(n, k, s, sd, 20)
rows = []; w0 = np.zeros(k, dtype=np.int64)
tab = {}
for z in C:
    for S in ([i for i in range(n) if z[i] == 1], [i for i in range(n) if z[i] == -1]):
        e = E(S); r = order_all(S, w0)
        st = 'budget' if r == 'budget' else ('orderable' if r is not None else 'not')
        key = ('E<=0' if e <= 0 else 'E>0', st); tab[key] = tab.get(key, 0) + 1
        T = U[S].sum(0); rows.append((len(S), int(T @ T), e, st))
both = 0; bothE = 0
for z in C:
    S1 = [i for i in range(n) if z[i] == 1]; S2 = [i for i in range(n) if z[i] == -1]
    bothE += (E(S1) <= 0 and E(S2) <= 0)
print(json.dumps(dict(seed=sd, relations=len(C), halves=2 * len(C), table={f'{a}|{b}': v for (a, b), v in sorted(tab.items())},
                      relations_both_halves_Ele0=bothE)))
es = sorted(r[2] for r in rows); print('E quantiles', es[0], es[len(es)//4], es[len(es)//2], es[3*len(es)//4], es[-1])
