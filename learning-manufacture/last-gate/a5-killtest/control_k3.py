"""Control K_3 (GF(3) linear template, RHS selectors, as in gf3.py): generic engines on the curriculum.
Expected: killed by the GF(3) cover equations (Gauss mod 3)."""
import sys, random, itertools, json, time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
from pysat.solvers import Cadical153
src = open('gf3.py').read()
ns = {}; exec(src.split('def rule(')[0], ns)   # only build / exact_cover_count / solve_mod3
build = ns['build']
out = open('logs/control_k3.jsonl', 'w')
rng = random.Random(3)

def state(cons, n, b):
    s = {('X', v) for v in range(n)}
    for j, (sc, co) in enumerate(cons):
        for v in sc:
            for d in range(3): s.add(('q', j, v, d))
        s.add(('C', j, b[j]))
    return frozenset(s)

def cover_eq_mod(les, s, q):
    inside = [L for L in les.values() if L <= s]
    ports = sorted(s, key=str); nc = len(inside)
    M = np.zeros((len(ports), nc + 1), dtype=np.int64); pi = {p: i for i, p in enumerate(ports)}
    for c, L in enumerate(inside):
        for p in L: M[pi[p], c] = 1
    M[:, nc] = 1
    r = 0
    for c in range(nc):
        piv = None
        for i in range(r, M.shape[0]):
            if M[i, c] % q: piv = i; break
        if piv is None: continue
        M[[r, piv]] = M[[piv, r]]
        inv = pow(int(M[r, c]), -1, q); M[r] = (M[r] * inv) % q
        nz = np.nonzero(M[:, c] % q)[0]
        for i in nz:
            if i != r: M[i] = (M[i] - M[i, c] * M[r]) % q
        r += 1
    # inconsistent row: all zero in coefficients, nonzero rhs
    for i in range(r, M.shape[0]):
        if M[i, nc] % q and not (M[i, :nc] % q).any(): return False
    return True

def lp(les, s):
    inside = [L for L in les.values() if L <= s]
    ports = sorted(s, key=str); pi = {p: i for i, p in enumerate(ports)}
    A = lil_matrix((len(ports), len(inside)))
    for c, L in enumerate(inside):
        for p in L: A[pi[p], c] = 1
    res = linprog(np.zeros(len(inside)), A_eq=A.tocsr(), b_eq=np.ones(len(ports)), bounds=(0, 1), method='highs')
    return res.status == 0

for n in [9, 12, 15, 18, 24]:
    m = int(1.5 * n)
    for trial in range(6):
        cons, les = build(n, m, rng)
        x = [rng.randrange(3) for _ in range(n)]
        bp = [sum(c * x[v] for v, c in zip(sc, co)) % 3 for sc, co in cons]
        # random b, keep only unsat (check by cover count with limit 1)
        while True:
            br = [rng.randrange(3) for _ in range(m)]
            if ns['exact_cover_count'](state(cons, n, br), les, limit=1) == 0: break
        sp, sr = state(cons, n, bp), state(cons, n, br)
        rec = dict(n=n, m=m, trial=trial,
                   gf3_planted=cover_eq_mod(les, sp, 3), gf3_random=cover_eq_mod(les, sr, 3),
                   gf2_planted=cover_eq_mod(les, sp, 2), gf2_random=cover_eq_mod(les, sr, 2),
                   lp_planted=lp(les, sp), lp_random=lp(les, sr))
        out.write(json.dumps(rec) + '\n'); out.flush()
    print('k3', n, flush=True)
