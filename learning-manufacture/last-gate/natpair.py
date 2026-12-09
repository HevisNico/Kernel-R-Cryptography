# Natural arrow-of-time pair on small n: A = packing unions of C, B = complements of packing unions.
# Disjoint iff [n] has no exact cover. Filters: no exact cover, min degree >= dmin, fractional exact cover LP feasible,
# A x = 1 solvable over GF(2) and GF(3) (no linear-threshold or mod-q linear separator; see 5.2).
import sys, random, itertools, subprocess, os
import numpy as np
from scipy.optimize import linprog
HERE = os.path.dirname(os.path.abspath(__file__))
def packings_unions(n, C):
    res = set(); masks = [sum(1 << v for v in t) for t in C]
    def rec(i, u):
        res.add(u)
        for j in range(i, len(masks)):
            if not (masks[j] & u): rec(j + 1, u | masks[j])
    rec(0, 0); return res
def gf_solvable(n, C, q):
    M = np.zeros((n, len(C) + 1), dtype=np.int64)
    for j, t in enumerate(C):
        for v in t: M[v, j] = 1
    M[:, -1] = 1; M %= q; r = 0; cols = len(C)
    for c in range(cols):
        piv = next((i for i in range(r, n) if M[i, c] % q), None)
        if piv is None: continue
        M[[r, piv]] = M[[piv, r]]; inv = pow(int(M[r, c]), q - 2, q); M[r] = (M[r] * inv) % q
        for i in range(n):
            if i != r and M[i, c]: M[i] = (M[i] - M[i, c] * M[r]) % q
        r += 1
        if r == n: break
    return not any(M[i, :cols].sum() % q == 0 and np.all(M[i, :cols] % q == 0) and M[i, -1] % q for i in range(n))
def lp_feasible(n, C):
    A = np.zeros((n, len(C)))
    for j, t in enumerate(C):
        for v in t: A[v, j] = 1
    r = linprog(np.zeros(len(C)), A_eq=A, b_eq=np.ones(n), bounds=(0, None), method='highs')
    return r.status == 0
def run_dt(n, Aset):
    s = ''.join('1' if x in Aset else '0' for x in range(1 << n))
    out = subprocess.run([os.path.join(HERE, 'dt')], input=f'{n}\n{s}\n', capture_output=True, text=True).stdout.split()
    return out
if __name__ == '__main__':
    n = int(sys.argv[1]); m = int(sys.argv[2]); trials = int(sys.argv[3]); dmin = int(sys.argv[4]); seed = int(sys.argv[5])
    rng = random.Random(seed); stats = dict(tried=0, cover=0, lowdeg=0, lp_inf=0, gf2=0, gf3=0, kept=0)
    alltrip = list(itertools.combinations(range(n), 3))
    for _ in range(trials):
        C = rng.sample(alltrip, m); stats['tried'] += 1
        deg = [0] * n
        for t in C:
            for v in t: deg[v] += 1
        if min(deg) < dmin: stats['lowdeg'] += 1; continue
        U = packings_unions(n, C)
        if (1 << n) - 1 in U: stats['cover'] += 1; continue
        if not lp_feasible(n, C): stats['lp_inf'] += 1; continue
        if not gf_solvable(n, C, 2): stats['gf2'] += 1; continue
        if not gf_solvable(n, C, 3): stats['gf3'] += 1; continue
        stats['kept'] += 1
        out = run_dt(n, U)
        print(f'n={n} m={m} kept#{stats["kept"]}: |A|={len(U)} DT-depth={out[0]} min-codim-nonbichromatic={out[1]}', flush=True)
    print(stats)
