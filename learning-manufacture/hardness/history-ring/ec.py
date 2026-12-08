"""Exact-cover non-forgeability instances of the natural key, and their cheap certificates.
Model: n points, k=c*n random 3-subsets (curriculum) in random order, greedy write
(lesson written iff its 3 points are silent) -> maximal packing P, W = union(P).
Forgery target W' = W - a + b (size kept, so no mod-3 obstruction), public-valid:
every curriculum triple meets W' and every point of W' lies in a triple inside W'.
EC(H,W'): variables x_e (e in H, e subset W'), each v in W' covered exactly once."""
import random, sys
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

def gen(n, c, rng):
    H = set()
    while len(H) < int(c * n):
        H.add(tuple(sorted(rng.sample(range(n), 3))))
    H = list(H); rng.shuffle(H)
    used = set(); P = []
    for e in H:
        if not (set(e) & used):
            P.append(e); used |= set(e)
    return H, P, used

def edges_in(H, Wp):
    return [e for e in H if set(e) <= Wp]

def public_valid(H, Wp):
    if any(not (set(e) & Wp) for e in H): return False
    E = edges_in(H, Wp)
    cov = set(v for e in E for v in e)
    return cov == Wp

def exact_cover_exists(E, Wp):
    inc = {v: [] for v in Wp}
    for e in E:
        for v in e: inc[v].append(e)
    def rec(left, alive):
        if not left: return True
        # choose most constrained point
        best = None; bc = None
        for v in left:
            cand = [e for e in inc[v] if e in alive]
            if best is None or len(cand) < len(bc):
                best, bc = v, cand
                if len(cand) <= 1: break
        for e in bc:
            s = set(e)
            na = {f for f in alive if not (set(f) & s)}
            if rec(left - s, na): return True
        return False
    return rec(frozenset(Wp), frozenset(E))

def in_rowspace_mod(E, pts, q):
    """is all-ones (over pts) in the F_q row space of the edge-point incidence matrix?"""
    idx = {v: i for i, v in enumerate(pts)}; m = len(pts)
    rows = []
    for e in E:
        r = [0] * m
        for v in e: r[idx[v]] = 1
        rows.append(r)
    # reduce target against echelon basis
    basis = []  # (pivot, row)
    for r in rows:
        r = r[:]
        for p, b in basis:
            if r[p]:
                f = r[p]; r = [(x - f * y) % q for x, y in zip(r, b)]
        piv = next((i for i, x in enumerate(r) if x), None)
        if piv is None: continue
        inv = pow(r[piv], q - 2, q); r = [(x * inv) % q for x in r]
        newb = []
        for p, b in basis:
            if b[piv]:
                f = b[piv]; b = [(x - f * y) % q for x, y in zip(b, r)]
            newb.append((p, b))
        basis = newb + [(piv, r)]
    t = [1] * m
    for p, b in basis:
        if t[p]:
            f = t[p]; t = [(x - f * y) % q for x, y in zip(t, b)]
    return not any(t)

def in_lattice(E, pts):
    """exact: all-ones in Z-row lattice (integer HNF)."""
    idx = {v: i for i, v in enumerate(pts)}; m = len(pts)
    rows = []
    for e in E:
        r = [0] * m
        for v in e: r[idx[v]] = 1
        rows.append(r)
    # HNF by column
    piv_rows = []
    col = 0; R = rows
    basis = []
    for col in range(m):
        nz = [r for r in R if r[col] != 0]
        rest = [r for r in R if r[col] == 0]
        while len(nz) > 1:
            nz.sort(key=lambda r: abs(r[col]))
            a = nz[0]
            new = [a]
            for r in nz[1:]:
                f = r[col] // a[col]
                r2 = [x - f * y for x, y in zip(r, a)]
                if r2[col] != 0: new.append(r2)
                else: rest.append(r2)
            nz = new
        if nz:
            b = nz[0]
            if b[col] < 0: b = [-x for x in b]
            basis.append((col, b))
        R = [r for r in rest if any(r)]
    t = [1] * m
    for col, b in basis:
        if t[col] % b[col] != 0: return False
        f = t[col] // b[col]; t = [x - f * y for x, y in zip(t, b)]
    return not any(t)

def lp_feasible(E, pts):
    if not E: return False
    idx = {v: i for i, v in enumerate(pts)}
    A = np.zeros((len(pts), len(E)))
    for j, e in enumerate(E):
        for v in e: A[idx[v], j] = 1
    res = linprog(np.zeros(len(E)), A_eq=A, b_eq=np.ones(len(pts)), bounds=(0, 1), method='highs')
    return res.status == 0

PRIMES = [2, 3, 5, 7, 11, 13]
def classify(E, Wp):
    pts = sorted(Wp)
    if set(v for e in E for v in e) != set(Wp): return 'trivial'
    if exact_cover_exists(E, Wp): return 'SAT'
    for q in PRIMES:
        if not in_rowspace_mod(E, pts, q): return 'mod%d' % q
    if not in_lattice(E, pts): return 'lattice'
    if not lp_feasible(E, pts): return 'LP'
    return 'clean'

if __name__ == '__main__':
    n = int(sys.argv[1]); c = float(sys.argv[2]); trials = int(sys.argv[3])
    rng = random.Random(int(sys.argv[4]) if len(sys.argv) > 4 else 1)
    from collections import Counter
    tot = Counter()
    for t in range(trials):
        H, P, W = gen(n, c, rng)
        outside = [b for b in range(n) if b not in W]
        cands = [(a, b) for a in W for b in outside]
        rng.shuffle(cands)
        got = 0
        for a, b in cands:
            Wp = (W - {a}) | {b}
            if not public_valid(H, Wp): tot['invalid'] += 1; continue
            E = edges_in(H, Wp)
            tot[classify(E, Wp)] += 1; got += 1
            if got >= 20: break
    print(n, c, dict(tot))
