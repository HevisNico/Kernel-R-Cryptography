# Round 2 checks: (A) disjoint-NP-pair gadget Z_{A,B}; (C) two-output pinning.
import itertools, random, sys
import numpy as np
random.seed(3)

def popcount_arr(a):
    c = np.zeros_like(a)
    b = a.copy()
    while b.any():
        c += b & 1; b >>= 1
    return c

def build_gadget(N, Nw, VA, VB, use_rep=True):
    L = 2*N if use_rep else N
    K = 2*L
    V = N + Nw
    def E(y):
        z = [(y >> (j % N)) & 1 for j in range(L)]  # (y,y) or y
        m = 0
        for j, b in enumerate(z): m |= 1 << (2*j + b)
        return m
    codes = {E(y): y for y in range(1 << N)}
    allK = (1 << K) - 1; allV = (1 << V) - 1
    n0 = 2*K + 2*V
    X = np.arange(1 << n0, dtype=np.int64)
    u0 = X & allK; v0 = (X >> K) & allV; u1 = (X >> (K+V)) & allK; v1 = (X >> (2*K+V)) & allV
    # lookup tables
    isCode = np.zeros(1 << K, bool); dec = np.zeros(1 << K, np.int64); Etab = np.zeros(1 << N, np.int64)
    for c, y in codes.items(): isCode[c] = True; dec[c] = y
    for y in range(1 << N): Etab[y] = E(y)
    def lower(u, v, Vrel):
        yv = v & ((1 << N) - 1); wv = v >> N
        ok_rel = np.array([Vrel[(yy, ww)] for yy in range(1 << N) for ww in range(1 << Nw)])
        rel = ok_rel[yv * (1 << Nw) + wv]
        sub = (u & ~Etab[yv]) == 0
        return (u == 0) | isCode[u] | (sub & rel)
    Lr = (u1 == 0) & (v1 == 0) & lower(u0, v0, VA)
    c0 = isCode[u0]; Ey = Etab[dec[u0]]
    Mid = c0 & ((u1 & Ey) == 0) & (v1 == 0)
    comp = allK & ~Ey
    U1 = c0 & (v0 == allV) & ((comp & ~u1) == 0) & lower(allK & ~u1, allV & ~v1, VB)
    U2 = (u1 == allK)
    Z = Lr | Mid | U1 | U2
    return Z, n0, K, V, Etab, allK, allV

def reach(Z, n0):
    NN = 1 << n0
    X = np.arange(NN, dtype=np.int64)
    P0 = np.zeros(NN, bool); P0[0] = Z[0]
    pc = popcount_arr(X)
    order = np.argsort(pc, kind='stable')
    # layer by layer
    for w in range(1, n0+1):
        idx = X[pc == w]
        acc = np.zeros(len(idx), bool)
        for i in range(n0):
            has = (idx >> i) & 1 == 1
            acc |= has & P0[idx ^ (1 << i)]
        P0[idx] = Z[idx] & acc
    P2 = np.zeros(NN, bool); P2[NN-1] = Z[NN-1]
    for w in range(n0-1, -1, -1):
        idx = X[pc == w]
        acc = np.zeros(len(idx), bool)
        for i in range(n0):
            nothas = (idx >> i) & 1 == 0
            acc |= nothas & P2[np.where(nothas, idx | (1 << i), 0)]
        P2[idx] = Z[idx] & acc
    return P0, P2

def check(N, Nw, VA, VB, use_rep=True):
    Z, n0, K, V, Etab, allK, allV = build_gadget(N, Nw, VA, VB, use_rep)
    P0, P2 = reach(Z, n0)
    A = {y for y in range(1 << N) if any(VA[(y, w)] for w in range(1 << Nw))}
    B = {y for y in range(1 << N) if any(VB[(y, w)] for w in range(1 << Nw))}
    ok = True
    for y in range(1 << N):
        Ey = int(Etab[y]); x = Ey | (allV << K) | ((allK & ~Ey) << (K+V))
        ok &= (bool(P0[x]) == (y in A)) and (bool(P2[x]) == (y in B))
    ok &= bool(Z[0]) and bool(Z[-1])
    ok &= (bool(P0[-1]) == bool(A & B))   # maximal chain inside Z iff A,B intersect
    return ok

def randrel(N, Nw, p):
    return {(y, w): random.random() < p for y in range(1 << N) for w in range(1 << Nw)}

if __name__ == '__main__':
    # exhaustive N=1, Nw=1
    keys = [(y, w) for y in range(2) for w in range(2)]
    bad = 0; tot = 0
    for bitsA in range(16):
        for bitsB in range(16):
            VA = {k: bool(bitsA >> i & 1) for i, k in enumerate(keys)}
            VB = {k: bool(bitsB >> i & 1) for i, k in enumerate(keys)}
            tot += 1
            if not check(1, 1, VA, VB): bad += 1
    print('gadget N=1 exhaustive: bad', bad, 'of', tot)
    # without repetition code (expect failures to show code distance matters) at N=2
    fails_norep = 0
    for trial in range(6):
        VA = randrel(2, 1, 0.3); VB = randrel(2, 1, 0.3)
        # make disjoint-ish randomly
        if not check(2, 1, VA, VB, use_rep=False): fails_norep += 1
    print('N=2 without repetition: failures', fails_norep, 'of 6')
    bad2 = 0
    for trial in range(int(sys.argv[1]) if len(sys.argv) > 1 else 4):
        VA = randrel(2, 1, 0.35); VB = randrel(2, 1, 0.35)
        if not check(2, 1, VA, VB): bad2 += 1
    print('gadget N=2 random: bad', bad2)
