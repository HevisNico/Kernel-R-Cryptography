"""Affine rule (free toggle, k=3) near the uniqueness density m/n = 0.9: CaDiCaL (CNF, no XOR reasoning) vs
Gaussian elimination over GF(2). Shows a polymorphism (affine) rule on which CDCL is exponential."""
import random, time, statistics as st, sys
from rules import instance, constraints
from measure import encode, run_solver

def gauss(n, L, g):
    m = len(L)
    rows = []
    for p in range(n):
        v = 0
        for j, T in enumerate(L):
            if p in T: v |= 1 << j
        rows.append((v, g[p]))
    piv = {}
    for v, b in rows:
        while v:
            h = v.bit_length() - 1
            if h in piv:
                pv, pb = piv[h]; v ^= pv; b ^= pb
            else:
                piv[h] = (v, b); break
        else:
            if b: return None
    x = 0
    for h in sorted(piv):
        v, b = piv[h]
        rest = v & ~(1 << h)
        if (bin(rest & x).count('1') + b) % 2: x |= 1 << h
    return x

def regular(n, rng, d=3, k=3):
    while True:
        st_ = [p for p in range(n) for _ in range(d)]; rng.shuffle(st_)
        L = [tuple(sorted(st_[i:i + k])) for i in range(0, len(st_), k)]
        if all(len(set(T)) == k for T in L) and len(set(L)) == len(L): return L

if __name__ == '__main__':
    r = dict(fam='free', dose='toggle', k=3, name='free toggle k=3')
    for n in (30, 45, 60, 75, 90, 120, 150):
        cs = []; gt = []; ok = 0; uns = 0
        for rep in range(5):
            rng = random.Random(31 * n + rep)
            L = regular(n, rng); S = [T for T in L if rng.random() < 0.5]
            N0 = [0] * n
            for T in S:
                for p in T: N0[p] += 1
            g = [v % 2 for v in N0]; L = sorted(L)
            inc, A, fixed = constraints(r, n, L, g)
            cl = encode(n, L, A, inc, fixed, r)
            rr, c, model = run_solver(cl, 1000000, time.time() + 60)
            cs.append(c); uns += rr is None
            t0 = time.time(); x = gauss(n, L, g); gt.append(time.time() - t0)
            N = [0] * n
            for j, T in enumerate(L):
                if x >> j & 1:
                    for p in T: N[p] += 1
            ok += [v % 2 for v in N] == g
        print(f'n={n}: CaDiCaL median conflicts {st.median(cs):.0f} (unsolved {uns}/5, budget 1M/60s); Gauss solved+verified {ok}/5, median {st.median(gt)*1000:.1f} ms', flush=True)
