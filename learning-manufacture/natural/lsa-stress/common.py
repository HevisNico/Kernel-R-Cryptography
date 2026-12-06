"""Shared instance generator (same law as natural/greedy.py) + small helpers. Self-contained copy."""
import random
import numpy as np
from scipy.stats import rankdata


def instance(n, k, rng):
    L = list({tuple(sorted(rng.sample(range(n), 3))) for _ in range(k)})
    order = L[:]; rng.shuffle(order); used = set(); P = []
    for T in order:
        if not (set(T) & used):
            P.append(T); used |= set(T)
    W = sorted(used); inside = [T for T in L if set(T) <= used]
    return W, inside, P, L


class Inst:
    def __init__(s, n, c, seed, gen=None):
        rng = random.Random(seed)
        s.n, s.k = n, int(round(c * n))
        if gen is None:
            s.W, s.inside, s.P, s.L = instance(n, s.k, rng)
        else:
            s.W, s.inside, s.P, s.L = gen(n, s.k, rng)
        s.idx = {e: i for i, e in enumerate(s.W)}
        s.m = len(s.inside); s.w = len(s.W)
        s.les = np.array([tuple(s.idx[e] for e in T) for T in s.inside], dtype=np.int64).reshape(-1, 3)
        s.inc = [[] for _ in range(s.w)]
        for j, T in enumerate(s.les):
            for e in T: s.inc[e].append(j)
        Pset = set(s.P)
        s.isP = np.array([T in Pset for T in s.inside])


def auc(score, lab):
    lab = np.asarray(lab, bool); score = np.asarray(score, float)
    r = rankdata(score); n1 = lab.sum(); n0 = len(lab) - n1
    if n1 == 0 or n0 == 0: return float('nan')
    return float((r[lab].sum() - n1 * (n1 + 1) / 2) / (n1 * n0))


def check(les, w, sol):
    c = np.zeros(w, int)
    for j in sol:
        for e in les[j]: c[e] += 1
    return bool(np.all(c == 1))
