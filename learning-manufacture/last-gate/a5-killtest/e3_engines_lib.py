import itertools, random
from ktarget import pval
import sys
P = int(sys.argv[1], 16)
# correlation-vote inverter (Bogdanov-Qiao style), then WalkSAT-like repair, then CDCL with phases
w1 = []
for i in range(5):
    c = sum((1 - 2 * pval(P, a)) * (1 - 2 * a[i]) for a in itertools.product((0, 1), repeat=5))
    w1.append(c)
def vote(P, W, b, n):
    sc = [0.0] * n
    for j, w in enumerate(W):
        for i, v in enumerate(w):
            # P(x) correlates with x_i with sign w1[i]: E[(-1)^{P}(-1)^{x_i}] = w1/32
            sc[v] += w1[i] * (1 - 2 * b[j])
    return [0 if s >= 0 else 1 for s in sc]  # (-1)^{x_v} ~ sign(sc)
def walk(P, W, b, n, x, steps):
    occ = [[] for _ in range(n)]
    for j, w in enumerate(W):
        for v in w: occ[v].append(j)
    x = x[:]
    bad = set(j for j, w in enumerate(W) if pval(P, tuple(x[v] for v in w)) != b[j])
    rnd = random.Random(1)
    for st in range(steps):
        if not bad: return x, st
        j = rnd.choice(tuple(bad)); w = W[j]
        if rnd.random() < 0.3:
            v = rnd.choice(w)
        else:
            best = None
            for v in w:
                x[v] ^= 1
                delta = sum(1 for jj in occ[v] if (pval(P, tuple(x[u] for u in W[jj])) != b[jj])) - \
                        sum(1 for jj in occ[v] if jj in bad)
                x[v] ^= 1
                if best is None or delta < best[0]: best = (delta, v)
            v = best[1]
        x[v] ^= 1
        for jj in occ[v]:
            if pval(P, tuple(x[u] for u in W[jj])) != b[jj]: bad.add(jj)
            else: bad.discard(jj)
    return None, steps

