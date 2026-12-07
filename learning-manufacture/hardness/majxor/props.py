"""Exact Boolean properties of MAJ5∘XOR_r, r=1,2,3 (variable index i -> block i//r).
Prints: balance, Walsh max per weight, resiliency, ANF degree, algebraic immunity (both sides),
stifle level (largest s such that every s-set and b can be forced), correlation with
degree-d polynomials of the block parities (exact for r=1, lower bound for r>1)."""
import numpy as np, itertools, sys
def table(r):
    k=5*r; x=np.arange(1<<k,dtype=np.int64)
    z=[np.zeros_like(x) for _ in range(5)]
    for i in range(k): z[i//r]^=(x>>i)&1
    return (sum(z)>=3).astype(np.int64), k
def fwht(f):
    a=(1-2*f).astype(np.int64).copy(); h=1; N=len(a)
    while h<N:
        a=a.reshape(-1,2,h); a=np.stack([a[:,0]+a[:,1],a[:,0]-a[:,1]],1).reshape(-1); h*=2
    return a
def anf_deg(f,k):
    a=f.copy()
    for i in range(k):
        a=a.reshape(-1,2,1<<i); a[:,1]^=a[:,0]; a=a.reshape(-1)
    w=np.array([bin(t).count('1') for t in range(1<<k)])
    return int(w[a==1].max())
def ann_deg(points,k,dmax):
    for d in range(0,dmax+1):
        mons=[m for m in range(1<<k) if bin(m).count('1')<=d]
        # column vectors: monomial evaluated on points (bitset int)
        cols=[]
        for m in mons:
            v=((points & m)==m)
            cols.append(int(''.join('1' if b else '0' for b in v[::-1]),2) if len(v) else 0)
        basis={}
        rank=0
        for c in cols:
            while c:
                h=c.bit_length()-1
                if h in basis: c^=basis[h]
                else: basis[h]=c; rank+=1; break
        if rank<len(mons): return d
    return None
def stifle(f,k,smax=3):
    idx=np.arange(1<<k); best=0
    for s in range(1,smax+1):
        ok=True
        for T in itertools.combinations(range(k),s):
            Tm=sum(1<<i for i in T); rest=idx[(idx&Tm)==0]
            subs=[sum(((u>>j)&1)<<T[j] for j in range(s)) for u in range(1<<s)]
            vals=np.stack([f[rest|sm] for sm in subs])
            c1=(vals==1).all(0).any(); c0=(vals==0).all(0).any()
            if not (c1 and c0): ok=False; break
        if ok: best=s
        else: break
    return best
def lowdeg_corr_maj5(d):
    f=[1 if bin(x).count('1')>=3 else 0 for x in range(32)]
    mons=[m for m in range(32) if bin(m).count('1')<=d]
    mt=[sum(1<<x for x in range(32) if x&m==m) for m in mons]
    ft=sum(f[x]<<x for x in range(32)); best=0
    for c in range(1<<len(mons)):  # feasible for d<=2 (16 mons); d=3 handled in C
        q=0
        for i,t in enumerate(mt):
            if c>>i&1: q^=t
        agree=32-bin(q^ft).count('1'); best=max(best,abs(2*agree-32))
    return best/32
for r in (1,2,3):
    f,k=table(r); N=1<<k
    W=fwht(f); w=np.array([bin(a).count('1') for a in range(N)])
    print(f"r={r} k={k} balanced={f.sum()==N//2}")
    per={int(t):float(np.abs(W[w==t]).max())/N for t in range(1,k+1)}
    nz={t:v for t,v in per.items() if v>0}
    res=min(nz)-1
    print("  max |Walsh|/2^k per nonzero weight:",nz," resiliency:",res)
    print("  ANF degree:",anf_deg(f,k))
    if '--noai' not in sys.argv:
        pts1=np.nonzero(f==1)[0]; pts0=np.nonzero(f==0)[0]
        print("  AI: annihilator of f:",ann_deg(pts1,k,4)," of 1+f:",ann_deg(pts0,k,4))
    print("  stifle level:",stifle(f,k,3))
print("degree-2 corr of MAJ5 (exact r=1; lower bound r>1):",lowdeg_corr_maj5(2))
