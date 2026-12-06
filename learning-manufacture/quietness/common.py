import os
import sys, random, numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "hardness"))
from planted import gen
def gen_null(n,d,rng,tries=100000):
    for t in range(tries):
        stubs=[e for e in range(n) for _ in range(d)]; rng.shuffle(stubs)
        L=[tuple(sorted(stubs[i:i+3])) for i in range(0,len(stubs),3)]
        if all(len(set(T))==3 for T in L) and len(set(L))==len(L): return L,t+1
    return None,tries
def gen_planted(n,d,rng):
    """returns L and plant index set (plant = triples of the generator's planted matching)"""
    st=rng.getstate()
    L=gen(n,d,rng)
    # recover plant: re-run perm with same state
    r2=random.Random(); r2.setstate(st); perm=list(range(n)); r2.shuffle(perm)
    plant={tuple(sorted(perm[i:i+3])) for i in range(0,n,3)}
    idx=[j for j,T in enumerate(L) if T in plant]; assert len(idx)==n//3
    return L, frozenset(idx)
def enum_covers(n,L,cap=10**6):
    inc=[[] for _ in range(n)]
    masks=[(1<<a)|(1<<b)|(1<<c) for a,b,c in L]
    for j,T in enumerate(L):
        for e in T: inc[e].append(j)
    full=(1<<n)-1; sols=[]; cur=[]
    def rec(covered):
        if covered==full: sols.append(frozenset(cur)); return len(sols)>=cap
        best=None;bc=99
        free=~covered & full
        while free:
            low=free&-free; e=low.bit_length()-1; free^=low
            c=[j for j in inc[e] if not masks[j]&covered]
            if len(c)<bc:
                bc=len(c); best=c
                if bc<=1: break
        if bc==0: return False
        for j in best:
            cur.append(j)
            if rec(covered|masks[j]): return True
            cur.pop()
        return False
    rec(0); return sols
def bp_marginals(n,L,iters=500,damp=0.5,tol=1e-10):
    m=len(L); inc=[[] for _ in range(n)]
    for j,T in enumerate(L):
        for s,e in enumerate(T): inc[e].append((j,s))
    D=max(len(x) for x in inc)
    PJ=np.full((n,D),m); PS=np.zeros((n,D),int)
    for e in range(n):
        for t,(j,s) in enumerate(inc[e]): PJ[e,t]=j; PS[e,t]=s
    r=np.ones((m+1,3)); r[m]=0  # var->factor ratio P(1)/P(0)
    h=np.ones((m+1,3))
    for it in range(iters):
        R=r[PJ,PS]; S=R.sum(1,keepdims=True); hn=1.0/np.maximum(S-R,1e-300)
        hnew=h.copy(); hnew[PJ,PS]=hn; hnew[m]=1
        h=damp*h+(1-damp)*hnew
        rn=np.empty_like(r)
        rn[:,0]=h[:,1]*h[:,2]; rn[:,1]=h[:,0]*h[:,2]; rn[:,2]=h[:,0]*h[:,1]; rn[m]=0
        rn=np.minimum(rn,1e200)
        diff=np.max(np.abs(np.log(rn[:m]+1e-300)-np.log(r[:m]+1e-300))); r=rn
        if diff<tol: break
    Rj=h[:m,0]*h[:m,1]*h[:m,2]
    return Rj/(1+Rj), it, diff
