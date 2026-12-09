# GF(2) filter of C_F <=> exists z with z_{S_j} in aff_GF2(P^{-1}(y_j)) for all j.  Full affine hulls make it trivial.
# Odd q: theta = 1/2 and a GF(q) measure on each fibre with marginals 1/2 (uniform works iff the fibre is balanced).
import itertools, numpy as np
def rank2(rows):
    M = np.array(rows, dtype=np.uint8) % 2; r = 0
    for c in range(M.shape[1]):
        piv = next((i for i in range(r, len(M)) if M[i, c]), None)
        if piv is None: continue
        M[[r, piv]] = M[[piv, r]]
        for i in range(len(M)):
            if i != r and M[i, c]: M[i] ^= M[r]
        r += 1
    return r
maj = lambda z: 2 * sum(z) > len(z)
preds = {'maj5': (5, maj), 'xorand': (5, lambda z: z[0]^z[1]^z[2]^(z[3]&z[4])),
         'majxor3(15)': (15, lambda z: maj([z[3*i]^z[3*i+1]^z[3*i+2] for i in range(5)])), 'xor3': (3, lambda z: z[0]^z[1]^z[2])}
for name, (k, P) in preds.items():
    for y in (0, 1):
        fib = [a for a in itertools.product((0, 1), repeat=k) if bool(P(a)) == bool(y)]
        rk = rank2([(1,) + a for a in fib])
        marg = [sum(a[i] for a in fib) / len(fib) for i in range(k)]
        print(f'{name:12s} y={y}: |fibre|={len(fib):6d}  affine-hull dim={rk-1:2d}/{k}  coordinate marginals={sorted(set(round(x,4) for x in marg))}')
