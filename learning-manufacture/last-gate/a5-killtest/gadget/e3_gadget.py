"""E3 [V]: gadget-level engines on the D-state of the A5 curriculum.
 (a) port multiplicities inside s (peeling needs a port covered by a single lesson inside s);
 (b) unit propagation on the exact-cover CNF at the root;
 (c) exact-cover LP (HiGHS) on planted b and on random b proven UNSAT by CDCL;
 (d) GF(p) lemma: rank of the marginal map R_b -> (G^3 marginals) over GF(2), GF(3), GF(5), Q (expected 3*60-2 = 178);
 (e) full GF(p) cover system rank vs augmented rank on a tiny UNSAT instance (K4 all triples)."""
import sys, random, json, time
sys.path.insert(0, '.')
from a5lib import *
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from pysat.solvers import Glucose4, Cadical153

out = open('logs/e3_gadget.log', 'w')
def say(*a):
    s = ' '.join(str(t) for t in a); print(s, flush=True); out.write(s + '\n'); out.flush()

def rank_mod(A, p):
    """rank over GF(p) (p prime) or over Q (p = 0, via float SVD-free elimination with fractions avoided: use numpy rank)"""
    if p == 0:
        return int(np.linalg.matrix_rank(A.astype(float)))
    A = (A % p).astype(np.int64); r = 0; rows, cols = A.shape
    inv = {a: pow(int(a), p - 2, p) for a in range(1, p)}
    for c in range(cols):
        piv = None
        nz = np.nonzero(A[r:, c])[0]
        if len(nz) == 0: continue
        piv = r + nz[0]
        A[[r, piv]] = A[[piv, r]]
        A[r] = (A[r] * inv[int(A[r, c])]) % p
        others = np.nonzero(A[:, c])[0]; others = others[others != r]
        if len(others): A[others] = (A[others] - np.outer(A[others, c], A[r])) % p
        r += 1
        if r == rows: break
    return r

def is_unsat(n, W, b):
    S = Cadical153(bootstrap_with=csp_cnf(n, W, b)[0]); r = S.solve(); S.delete(); return r is False

rng = random.Random(33)
# (d) marginal-map lemma
for bb in [ONE, 7, 31]:
    cols = [(a, c, solve3(2, (a, c), bb)) for a in range(G) for c in range(G)]
    M = np.zeros((180, len(cols)), dtype=np.int64)
    for k, t in enumerate(cols):
        for r in range(3): M[r * 60 + t[r], k] = 1
    say('(d) b=%d marginal map 180x3600 ranks:' % bb, {p: rank_mod(M, p) for p in (2, 3, 5, 0)})

# (a)(b)(c) on d=4 instances
for n in (6, 9, 12):
    for trial in range(3):
        W = regular(n, 4, rng); m = len(W)
        x = [rng.randrange(G) for _ in range(n)]; bp = phi(W, x)
        while True:
            br = [rng.randrange(G) for _ in range(m)]
            if is_unsat(n, W, br): break
        for kind, b in (('planted', bp), ('random-UNSAT', br)):
            K = Gadget(n, W, restrict_b=b); s = K.D_state(b); hub = set(K.hub)
            inside = [i for i, L in enumerate(K.lessons) if L <= s]
            mult = {}
            for i in inside:
                for p in K.lessons[i] - hub: mult[p] = mult.get(p, 0) + 1
            ports = sorted(s - hub)
            minmult = min(mult.get(p, 0) for p in ports)
            # LP
            pidx = {p: k for k, p in enumerate(ports)}
            rows, colsI = [], []
            for k, i in enumerate(inside):
                for p in K.lessons[i] - hub: rows.append(pidx[p]); colsI.append(k)
            A = coo_matrix((np.ones(len(rows)), (rows, colsI)), shape=(len(ports), len(inside))).tocsr()
            ts = time.time()
            res = linprog(np.zeros(len(inside)), A_eq=A, b_eq=np.ones(len(ports)), bounds=(0, 1), method='highs')
            # unit propagation on the exact-cover CNF
            from e5_cdcl import gadget_cnf
            cls = gadget_cnf(n, W, b); S = Glucose4(bootstrap_with=cls)
            st, implied = S.propagate(assumptions=[]); S.delete()
            nles = len(inside)
            implied_les = [l for l in implied if abs(l) <= nles]
            say('n=%d m=%d %s: lessons inside s=%d ports=%d min multiplicity=%d | LP status=%s (%s) %.1fs | root UP ok=%s implied lesson literals=%d'
                % (n, m, kind, nles, len(ports), minmult, res.status, res.message.split('.')[0], time.time() - ts, st, len(implied_les)))

# (e) full GF(p) system on a tiny UNSAT instance
W = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]; n = 4
for t in range(2):
    while True:
        b = [rng.randrange(G) for _ in range(4)]
        if is_unsat(n, W, b): break
    K = Gadget(n, W, restrict_b=b); s = K.D_state(b); hub = set(K.hub)
    inside = [i for i, L in enumerate(K.lessons) if L <= s]
    ports = sorted(s - hub); pidx = {p: k for k, p in enumerate(ports)}
    A = np.zeros((len(ports), len(inside)), dtype=np.int64)
    for k, i in enumerate(inside):
        for p in K.lessons[i] - hub: A[pidx[p], k] = 1
    Aug = np.hstack([A, np.ones((len(ports), 1), dtype=np.int64)])
    r = {}
    for p in (2, 3, 5):
        ts = time.time(); r[p] = (rank_mod(A, p), rank_mod(Aug, p));
    say('(e) K4 UNSAT b=%s: rank(A), rank(A|1) over GF(2),GF(3),GF(5):' % b, r, '-> solvable (no refutation) iff equal')
