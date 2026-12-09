# Check: any separator tau of (A,B) yields a Z-monotone separator sigma of (P0,P2) on the gadget.
import os
import random, sys, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from gadget_check import build_gadget, reach, randrel
random.seed(17)

def sigma_from_tau(N, Nw, tau, K, V, Etab, allK, allV, n0):
    codes = {int(Etab[y]): y for y in range(1 << N)}
    S = np.zeros(1 << n0, bool)
    for x in range(1 << n0):
        u0 = x & allK; u1 = (x >> (K+V)) & allK; v1 = (x >> (2*K+V)) & allV
        if u0 not in codes:
            S[x] = (u1 == 0 and v1 == 0)
        else:
            y = codes[u0]; comp = allK & ~int(Etab[y])
            S[x] = tau[y] if (u1 & ~comp) == 0 else False
    return S

def check(N, Nw, VA, VB):
    Z, n0, K, V, Etab, allK, allV = build_gadget(N, Nw, VA, VB)
    P0, P2 = reach(Z, n0)
    A = {y for y in range(1 << N) if any(VA[(y, w)] for w in range(1 << Nw))}
    B = {y for y in range(1 << N) if any(VB[(y, w)] for w in range(1 << Nw))}
    assert not (A & B)
    free = [y for y in range(1 << N) if y not in A and y not in B]
    ok = True
    for bits in itertools.product([0, 1], repeat=len(free)):
        tau = {y: (1 if y in A else 0) for y in range(1 << N)}
        for y, b in zip(free, bits): tau[y] = b
        S = sigma_from_tau(N, Nw, tau, K, V, Etab, allK, allV, n0)
        ok &= bool(np.all(S[P0])) and not bool(np.any(S[P2]))
        Zi = np.nonzero(Z)[0]
        for x in Zi:
            if not S[x]: continue
            for i in range(n0):
                if not (x >> i) & 1:
                    y = x | (1 << i)
                    if Z[y] and not S[y]: ok = False
    return ok

bad = 0; tot = 0
keys = [(y, w) for y in range(2) for w in range(2)]
for bitsA in range(16):
    for bitsB in range(16):
        VA = {k: bool(bitsA >> i & 1) for i, k in enumerate(keys)}
        VB = {k: bool(bitsB >> i & 1) for i, k in enumerate(keys)}
        A = {y for y in range(2) if VA[(y,0)] or VA[(y,1)]}; B = {y for y in range(2) if VB[(y,0)] or VB[(y,1)]}
        if A & B: continue
        tot += 1
        if not check(1, 1, VA, VB): bad += 1
print('Z-monotone sigma from tau, N=1 exhaustive disjoint pairs: bad', bad, 'of', tot)
