import numpy as np, itertools, collections, sys
P=np.fromfile(sys.argv[1],dtype=np.uint32)
pts=np.arange(32)
bits=((pts[:,None]>>np.arange(5))&1)  # 32x5
def tt(p): return ((int(p)>>pts)&1)
# Walsh coefficients
chars=[]
for S in range(32):
    chars.append(np.array([(-1)**bin(x&S).count('1') for x in range(32)]))
chars=np.array(chars)
def stats(p):
    f=tt(p); F=1-2*f
    W=chars@F  # Walsh
    bal = W[0]==0
    # resilience: largest r with W[S]==0 for all |S|<=r (incl S=0)
    r=-1
    for d in range(0,6):
        if all(W[S]==0 for S in range(32) if bin(S).count('1')==d): r=d
        else: break
    # GF2 degree via ANF
    a=f.copy()
    for i in range(5):
        for x in range(32):
            if x>>i&1: a[x]^=a[x^(1<<i)]
    deg=max([bin(x).count('1') for x in range(32) if a[x]] or [0])
    # min degree of nonzero Walsh (beyond 0)
    nz=[bin(S).count('1') for S in range(1,32) if W[S]!=0]
    mindeg=min(nz) if nz else None
    # pairwise-uniform support for each value? (needed for SA/SoS hardness): check existence of distribution on P^{-1}(b) with uniform pairwise marginals - LP
    return bal,r,deg,mindeg
# canonical form under S5 permutations and input negations
perms=list(itertools.permutations(range(5)))
def canon(p):
    f=tt(p); best=None
    for pi in perms:
        for neg in range(32):
            # g(x)=f(pi-permuted x ^ neg)
            idx=[]
            for x in range(32):
                y=0
                for i in range(5):
                    if (x>>i)&1: y|=1<<pi[i]
                idx.append(y^neg)
            g=f[idx]; v=int(sum(int(g[x])<<x for x in range(32)))
            for vv in (v, v^0xffffffff):
                if best is None or vv<best: best=vv
    return best
cls=collections.Counter(); reps={}
seen=set()
for p in P:
    c=canon(p) if False else None
    s=stats(p); cls[s]+=1
    if s not in reps: reps[s]=int(p)
for s,c in sorted(cls.items(), key=lambda t:(-t[0][1],t[0][2])):
    print(s, c, hex(reps[s]))
