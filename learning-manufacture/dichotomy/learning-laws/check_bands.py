"""k >= 3, C >= 2: NP-hardness for EVERY t <= kC-1 by count-only reductions (the order never bites).

Ports below the cap are exact ("exactly v writers"); a port at the cap only says ">= C writers".
Building blocks (lessons of exactly k ports):
  preload(x, v)  : v-1 forced dummy lessons {x, w, w', ...} with private ports of target 1
  colour c       : target C, with C-1 dummies  -> needs >= 1 option lesson through c
  free port f    : target C, with C dummies    -> no constraint (used for padding)
Band j (j exact ports per option lesson, k-j saturated):  needs  (k-j)C < t  (write options first)
and  sum of exact targets + (k-j)C >= t  (unchosen options blocked).  Exact targets <= C-1.
  j = k : exact cover by k-sets (X3C)                      t <= k(C-1)
  j = 2 : perfect matching meeting every colour  (SAT: even cycle per variable)   (k-2)C < t <= kC-2
  j = 1 : one option per group covering every colour (SAT: implication chain)     (k-1)C < t <= kC-1
  3 <= j < k : exact cover by j-sets, options padded with free ports       (k-j)C < t <= kC-j
Band j covers (k-j)C < t <= kC-j; all bands j = 1..k together cover 1..kC-1 for every k >= 3,
C >= 2 (the three bands j in {k, 2, 1} alone leave gaps, e.g. k=5, C=2, t=6).
"""
import random, itertools, sys
from collections import Counter
from law import *
from common import replay, exact_cover

rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 21)
TR = int(sys.argv[2]) if len(sys.argv) > 2 else 40


class Builder:
    def __init__(s, k, t, C):
        s.k, s.t, s.C = k, t, C
        s.ports, s.target, s.lessons = {}, {}, []
        s.priv = 0

    def P(s, name, target=None):
        if name not in s.ports:
            s.ports[name] = len(s.ports)
            s.target[name] = target
        return s.ports[name]

    def fresh(s):
        s.priv += 1
        return s.P(('w', s.priv), 1)

    def lesson(s, names):
        L = [s.P(x) for x in names]
        assert len(set(L)) == len(L)
        while len(L) < s.k:
            L.append(s.fresh())
        assert len(L) == s.k
        s.lessons.append(tuple(L))

    def dummies(s, name, r):
        for _ in range(r):
            s.lesson([name])

    def exact(s, name, v):
        s.P(name, v); s.dummies(name, v - 1)

    def colour(s, name):
        s.P(name, s.C); s.dummies(name, s.C - 1)

    def free(s):
        if ('f',) not in s.ports:
            s.P(('f',), s.C); s.dummies(('f',), s.C)
        return ('f',)

    def pad(s, names):
        # options: pad saturated slots with the free port
        while len(names) < s.k:
            names = names + [s.free()] if s.free() not in names else names + [('f', len(names))]
            if names[-1] not in s.ports:
                s.P(names[-1], s.C); s.dummies(names[-1], s.C)
        return names

    def instance(s):
        n = len(s.ports)
        g = [0] * n
        for x, i in s.ports.items():
            g[i] = s.target[x]
        return (s.t, s.C, 1, 'sum'), n, s.lessons, tuple(g)


def sat(nv, cls):
    return any(all(any((lit > 0) == a[abs(lit) - 1] for lit in cl) for cl in cls)
               for a in itertools.product((False, True), repeat=nv))


def rand_sat():
    nv = rng.randint(1, 3); nc = rng.randint(1, 4)
    cls = []
    for _ in range(nc):
        sz = rng.randint(1, min(3, nv))
        vs = rng.sample(range(1, nv + 1), sz)
        cls.append([v if rng.random() < 0.5 else -v for v in vs])
    return nv, cls


def occurrences(nv, cls):
    occ = {i: [] for i in range(1, nv + 1)}
    for ci, cl in enumerate(cls):
        for lit in cl:
            occ[abs(lit)].append((ci, lit > 0))
    for i in occ:
        if not occ[i]:
            occ[i].append((None, True))
    return occ


def band1(k, t, C, nv, cls):
    v = max(1, t - (k - 1) * C)
    assert (k - 1) * C < t and v <= C - 1
    B = Builder(k, t, C)
    for ci in range(len(cls)):
        B.colour(('cl', ci))
    occ = occurrences(nv, cls)
    for i, lst in occ.items():
        m = len(lst)
        for j in range(m):
            B.colour(('ch', i, j))
        for j, (ci, pos) in enumerate(lst):
            x = ('x', i, j); B.exact(x, v)
            occT = [('cl', ci)] if (ci is not None and pos) else []
            occF = [('cl', ci)] if (ci is not None and not pos) else []
            B.lesson(B.pad([x, ('ch', i, (j - 1) % m)] + occT))
            B.lesson(B.pad([x, ('ch', i, j)] + occF))
    return B.instance()


def band2(k, t, C, nv, cls):
    assert (k - 2) * C < t
    need = t - (k - 2) * C          # sum of the two exact targets must reach this
    v1 = min(C - 1, max(1, need - 1)); v2 = max(1, need - v1)
    assert v1 <= C - 1 and v2 <= C - 1
    B = Builder(k, t, C)
    for ci in range(len(cls)):
        B.colour(('cl', ci))
    occ = occurrences(nv, cls)
    for i, lst in occ.items():
        m = max(2, len(lst))
        L = 2 * m
        for l in range(L):
            B.exact(('y', i, l), v1 if l % 2 == 0 else v2)
        pos_occ = [ci for ci, p in lst if p and ci is not None]
        neg_occ = [ci for ci, p in lst if not p and ci is not None]
        for l in range(L):
            e = [('y', i, l), ('y', i, (l + 1) % L)]
            pool = pos_occ if l % 2 == 0 else neg_occ
            col = [('cl', pool.pop())] if pool else []
            B.lesson(B.pad(e + col))
    return B.instance()


def bandk_x3c(k, t, C):
    v = -(-t // k)
    assert v <= max(C - 1, 1) or t <= C
    q = rng.randint(1, 2); n = k * q + rng.choice([0, 0, 1])
    fam = list({tuple(sorted(rng.sample(range(n), k))) for _ in range(rng.randint(2, 6))})
    B = Builder(k, t, C)
    for p in range(n):
        B.exact(('u', p), v)
    for T in fam:
        B.lesson([('u', p) for p in T])
    return B.instance(), exact_cover(n, fam, set(range(n)))


def bandj_xjc(k, j, t, C):
    """Band j (3 <= j < k): exact cover by j-sets, k-j free ports per option."""
    v = max(1, -(-(t - (k - j) * C) // j))
    assert v <= C - 1 and (k - j) * C < t <= k * C - j
    q = rng.randint(1, 2); n = j * q + rng.choice([0, 0, 1])
    fam = list({tuple(sorted(rng.sample(range(n), j))) for _ in range(rng.randint(2, 6))})
    B = Builder(k, t, C)
    for p in range(n):
        B.exact(('u', p), v)
    for T in fam:
        B.lesson(B.pad([('u', p) for p in T]))
    return B.instance(), exact_cover(n, fam, set(range(n)))


stats = Counter()
for (k, C) in [(5, 2)]:
    for t in range(1, k * C):
        js = [j for j in range(1, k + 1) if (k - j) * C < t <= k * C - j]
        stats[('cover: some band j in 1..k for (k=%d,C=%d,t=%d)' % (k, C, t), bool(js))] += 1
        for j in js:
            if not 3 <= j < k:
                continue
            for trial in range(TR):
                (law, n, c, g), truth = bandj_xjc(k, j, t, C)
                S = lived_search(law, n, c, g)
                stats[('band j=%d (k=%d,C=%d,t=%d): lived<=>truth' % (j, k, C, t), (S is not None) == truth)] += 1
                if S is not None:
                    stats[('  replay YES witnesses', replay(law, n, c, S, g))] += 1
for (k, C) in [(3, 2), (3, 3), (4, 2)]:
    for t in range(1, k * C):
        bands = []
        if t <= k * (C - 1):
            bands.append('k')
        if (k - 2) * C < t <= k * C - 2:
            bands.append(2)
        if (k - 1) * C < t <= k * C - 1:
            bands.append(1)
        stats[('cover: some band for (k=%d,C=%d,t=%d)' % (k, C, t), bool(bands))] += 1
        for b in bands:
            for trial in range(TR):
                if b == 'k':
                    (law, n, c, g), truth = bandk_x3c(k, t, C)
                else:
                    nv, cls = rand_sat(); truth = sat(nv, cls)
                    law, n, c, g = (band1 if b == 1 else band2)(k, t, C, nv, cls)
                S = lived_search(law, n, c, g)
                stats[('band %s (k=%d,C=%d,t=%d): lived<=>truth' % (b, k, C, t), (S is not None) == truth)] += 1
                if S is not None:
                    stats[('  replay YES witnesses', replay(law, n, c, S, g))] += 1
for kk in sorted(stats, key=str):
    print(kk, stats[kk])
print('ALL PASS' if all(v for (nm, v) in stats) else 'FAILURES')
