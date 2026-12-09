# Shared: random d-regular 3-uniform curricula (configuration model), GF(q) filter, Berge-girth switching, natural CNF.
import random, itertools
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import numpy as np
from natpair import gf_solvable

def regular(n, d, rng):
    while True:
        pts = [v for v in range(n) for _ in range(d)]; rng.shuffle(pts)
        C = [tuple(sorted(pts[3*i:3*i+3])) for i in range(len(pts)//3)]
        if all(len(set(t)) == 3 for t in C) and len(set(C)) == len(C): return C

def incidence(n, C):
    inc = [[] for _ in range(n)]
    for j, t in enumerate(C):
        for v in t: inc[v].append(j)
    return inc

def cycles_through(C, inc, L, g):
    """Number of Berge cycles of length 2..g through lesson L (each cycle counted twice: both directions)."""
    cnt = 0
    # path state: current lesson, entry port, visited lessons, visited ports, length (#lessons so far)
    def rec(cur, port_in, vl, vp, k):
        nonlocal cnt
        for v in C[cur]:
            if v == port_in or v in vp: continue
            for M in inc[v]:
                if M == cur: continue
                if M == L:
                    if k >= 2 and v != start_port[0]: cnt += 1
                    continue
                if M in vl or k + 1 > g: continue
                vl.add(M); vp.add(v); rec(M, v, vl, vp, k + 1); vl.discard(M); vp.discard(v)
    start_port = [None]
    for p0 in C[L]:
        start_port[0] = p0
        for M in inc[p0]:
            if M == L: continue
            rec(M, p0, {L, M}, {p0}, 2)
    return cnt

def bad_lessons(C, inc, g):
    return [j for j in range(len(C)) if cycles_through(C, inc, j, g) > 0]

def girth_switch(n, d, C, g, rng, max_steps=20000):
    """Switchings (swap one port between two lessons) until no Berge cycle of length <= g. Returns (C, ok)."""
    C = [list(t) for t in C]
    inc = incidence(n, C)
    def ok_lesson(t): return len(set(t)) == 3
    bad = bad_lessons(C, inc, g)
    steps = 0
    while bad and steps < max_steps:
        steps += 1
        L = rng.choice(bad); M = rng.randrange(len(C))
        if M == L: continue
        i = rng.randrange(3); k = rng.randrange(3)
        v, w = C[L][i], C[M][k]
        if v == w or w in C[L] or v in C[M]: continue
        before = cycles_through(C, inc, L, g) + cycles_through(C, inc, M, g)
        C[L][i], C[M][k] = w, v
        inc[v].remove(L); inc[v].append(M); inc[w].remove(M); inc[w].append(L)
        after = cycles_through(C, inc, L, g) + cycles_through(C, inc, M, g)
        if after > before or (after == before and rng.random() < 0.5):
            C[L][i], C[M][k] = v, w
            inc[v].remove(M); inc[v].append(L); inc[w].remove(L); inc[w].append(M)
            continue
        if steps % 50 == 0 or after == 0:
            bad = bad_lessons(C, inc, g)
        else:
            bad = [j for j in bad if j != L and j != M] + ([L] if cycles_through(C, inc, L, g) else []) + ([M] if cycles_through(C, inc, M, g) else [])
    bad = bad_lessons(C, inc, g)
    C = [tuple(sorted(t)) for t in C]
    return C, not bad

def berge_girth(n, C, gmax=6):
    inc = incidence(n, C)
    for g in range(2, gmax + 1):
        if any(cycles_through(C, inc, j, g) for j in range(len(C))): return g
    return f'>{gmax}'

def natural_cnf(n, C):
    inc = incidence(n, C); cls = []
    for v in range(n):
        lits = [j + 1 for j in inc[v]]
        cls.append(lits)
        for a, b in itertools.combinations(lits, 2): cls.append([-a, -b])
    return cls

def filters_ok(n, C):
    return gf_solvable(n, C, 2) and gf_solvable(n, C, 3)
