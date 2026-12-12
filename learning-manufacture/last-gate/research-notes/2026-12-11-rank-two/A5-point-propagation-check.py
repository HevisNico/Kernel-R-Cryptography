"""Finite arithmetic certificate for the one-point propagation bounds.
Uses only the Python standard library. All bounds rounded upward as rationals.
"""
from itertools import permutations
from collections import Counter
from fractions import Fraction as F

G = [p for p in permutations(range(5))
     if sum(p[i] > p[j] for i in range(5) for j in range(i+1, 5)) % 2 == 0]
assert len(G) == 60 and G[0] == tuple(range(5))
index = {p: i for i, p in enumerate(G)}
mul = [[index[tuple(a[b[i]] for i in range(5))] for b in G] for a in G]
inv = [next(b for b in range(60) if mul[a][b] == 0) for a in range(60)]
kind = [sum(p[i] != i for i in range(5)) for p in G]
T = sorted(set(kind))
counts = Counter(kind)
assert counts == {0: 1, 3: 20, 4: 15, 5: 24}
C = {}
for t in T:
    for h in range(60):
        if kind[h] != t:
            continue
        tab = Counter((kind[b], kind[mul[inv[b]][inv[h]]]) for b in range(60))
        if t in C:
            assert tab == C[t]
        else:
            C[t] = tab
    print('type', t, 'convolution table:', [[C[t][u,v] for v in T] for u in T])

# Check the first factor pass directly for every h.
Stab = [{i for i,p in enumerate(G) if p[k] == k} for k in range(5)]
for h in range(60):
    good = sum(any(mul[mul[h][b]][c] == 0 for b in B for c in E)
               for B in Stab for E in Stab)
    assert good == 25 - 2*kind[h]

# Independent erasures of probability 1/100.
eps = F(1,100)
p = {t: eps + (1-eps)*F(5-t,5) for t in T}
scale = 10**9
def up(x):
    return F(-(-x.numerator*scale//x.denominator), scale)

q0 = {t: 1-(1-eps)**2*F(2*t,25) for t in T}
a = {t: up(p[t]*q0[t]**3) for t in T}
print('a1', [float(a[t]) for t in T])
for j in range(1,5):
    q = {t: min(F(1), up(sum(k*a[u]*a[v] for (u,v),k in C[t].items()))) for t in T}
    root = up(sum(counts[t]*p[t]*q[t]**4 for t in T if t))
    print('root round', j+1, 'q', [float(q[t]) for t in T], 'expected wrong <=', float(root))
    if j == 3:
        assert root < F(81,1000)
    a = {t: up(p[t]*q[t]**3) for t in T}
    print('a'+str(j+1), [float(a[t]) for t in T])
