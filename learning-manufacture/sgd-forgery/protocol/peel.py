"""Orderability = reverse peeling.  In an all-update run of S from w0 the weights before the LAST step are
w0 + T - v whatever the order, so S is orderable iff some v has <w0+T-v, v> < 1 and S-v is orderable.
Monotone case (all <u_i,u_j> >= 0): removing an element never raises another's margin => peeling is
confluent (any greedy choice decides).  Signed case: confluence can fail.  We measure, on random subsets
how often random greedy peelings disagree with each other and with the exact BFS.
Usage: python3 -I peel.py seed"""
import sys, os, random, json, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from plant import data
n, k, s = 300, 75, 5; sd = int(sys.argv[1])
X, Y = data(n, k, s, sd)
Us = np.zeros((n, k), dtype=np.int64)
for i, (x, y) in enumerate(zip(X, Y)): Us[i, list(x)] = y
def peel(U, S, rg, th=1):
    S = list(S); T = U[S].sum(0)
    while S:
        ok = [v for v in S if int((T - U[v]) @ U[v]) < th]
        if not ok: return False
        v = rg.choice(ok); S.remove(v); T = T - U[v]
    return True
def exact(U, S, cap=50000, th=1):
    S = list(S); F = U[S].sum(0); layer = {0: np.zeros(k, dtype=np.int64)}
    for _ in range(len(S)):
        nxt = {}
        for m, w in layer.items():
            for j, i in enumerate(S):
                if m >> j & 1 or int(U[i] @ w) >= th: continue
                m2 = m | 1 << j
                if m2 in nxt: continue
                w2 = w + U[i]; TR = F - w2; r = len(S) - bin(m2).count('1')
                if int(w2 @ TR) + (int(TR @ TR) - s * r) // 2 > (th - 1) * r: continue
                nxt[m2] = w2
        if not nxt: return False
        if len(nxt) > cap: return None
        layer = nxt
    return True
rg = random.Random(sd)
out = {}
for name, U, th in (('signed', Us, 1), ('unsigned_th3', np.abs(Us), 3), ('unsigned_th2', np.abs(Us), 2)):
    st = dict(sets=0, all_peel=0, none_peel=0, mixed=0, exact_true=0, exact_false=0, greedy_wrong=0, Epos_orderable=0)
    for trial in range(400):
        m = rg.randint(6, 16) if th == 1 else rg.randint(4, 9); S = rg.sample(range(n), m)
        r = [peel(U, S, random.Random(t), th) for t in range(30)]
        st['sets'] += 1
        if all(r): st['all_peel'] += 1
        elif not any(r): st['none_peel'] += 1
        else: st['mixed'] += 1
        ex = exact(U, S, th=th)
        if ex is True: st['exact_true'] += 1
        if ex is False: st['exact_false'] += 1
        if ex is True and not any(r): st['greedy_wrong'] += 1
        T = U[S].sum(0); E = (int(T @ T) - s * m) // 2
        if E > (th - 1) * m and ex: st['Epos_orderable'] += 1
    out[name] = st
print(json.dumps(dict(seed=sd, **out)))
