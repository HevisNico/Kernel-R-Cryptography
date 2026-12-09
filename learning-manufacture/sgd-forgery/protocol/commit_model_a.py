"""Committed order, model A: the forger chooses data (adds crafted, teacher-consistent rows) and the committed order.
For each real example e of an instance, add three new rows p, q1, q2 with labels y_e (teacher-consistent):
   x_p disjoint from x_e, x_q1 = 3 features of e + 2 of p, x_q2 = the other 5, so u_e + u_p = u_q1 + u_q2.
Committed order pi = [e, q1, p, q2] + rest (rest of the real data, random order). From w = 0:
   run with e : e updates, q1 silent (margin 3), p updates (margin 0), q2 silent (margin 5)
   run w/o e  : q1 updates, p silent (margin 2), q2 updates (margin 0)        -> same weights.
Verified by exact replay. Also counts e silenceable (one same-label neighbour placed first).
Usage: python3 -I commit_model_a.py n k s seed"""
import sys, os, json, random, itertools, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from commit import verify
import plant

def main():
    n, k, s, sd = (int(a) for a in sys.argv[1:5])
    rg0 = random.Random(sd); wt = [rg0.gauss(0, 1) for _ in range(k)]   # same teacher as plant.data
    X, Y = plant.data(n, k, s, sd)
    lab = lambda T: 1 if sum(wt[j] for j in T) >= 0 else -1
    rows = set(zip(X, Y)); rg = random.Random(sd + 555)
    ok = tried = 0; silenceable = 0
    for e in range(n):
        tried += 1
        # silenceable: some other same-label row sharing a feature
        if any(Y[j] == Y[e] and set(X[j]) & set(X[e]) for j in range(n) if j != e): silenceable += 1
        done = False
        for _ in range(4000):
            P = tuple(sorted(rg.sample([f for f in range(k) if f not in X[e]], 5)))
            if lab(P) != Y[e] or (P, Y[e]) in rows: continue
            a = rg.sample(list(X[e]), 3); b = rg.sample(list(P), 2)
            q1 = tuple(sorted(a + b)); q2 = tuple(sorted(set(X[e]) - set(a) | set(P) - set(b)))
            if lab(q1) != Y[e] or lab(q2) != Y[e] or (q1, Y[e]) in rows or (q2, Y[e]) in rows: continue
            XX = X + [P, q1, q2]; YY = Y + [Y[e]] * 3; ip, i1, i2 = n, n + 1, n + 2
            rest = [i for i in range(n) if i != e]; rg.shuffle(rest)
            pi = [e, i1, ip, i2] + rest
            if verify(pi, e, XX, YY, k, n + 3): ok += 1; done = True; break
    print(json.dumps(dict(n=n, k=k, seed=sd, modelA_committed_planted=ok, attempted=tried, e_silenceable_modelB=silenceable)))

if __name__ == "__main__":
    main()
