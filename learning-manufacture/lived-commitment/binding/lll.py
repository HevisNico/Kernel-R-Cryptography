# Lattice attack: integer kernel of M (2-core) via LLL on [I | W*M^T], then BKZ on the kernel basis.
# A reduced vector (or +-sum/diff of two) that is ternary with one + and one - per touched port is a switch.
import sys, json, time, numpy as np
from fpylll import IntegerMatrix, LLL, BKZ
from fpylll.algorithms.bkz2 import BKZReduction
from common import inst, two_core, verify
def is_switch(L,core,v):
    if not np.all(np.abs(v)<=1) or not v.any(): return False
    A=[core[j] for j in np.where(v==1)[0]]; B=[core[j] for j in np.where(v==-1)[0]]
    return verify(L,A,B)
def attack(n,c,seed,beta=20):
    L=inst(n,c,seed); core=two_core(n,L); K=len(core); W=1000
    Bm=IntegerMatrix(K,K+n)
    for j,i in enumerate(core):
        Bm[j,j]=1
        for p in L[i]: Bm[j,K+p]=W
    t=time.time(); LLL.reduction(Bm); tl=time.time()-t
    ker=[ [Bm[r,j] for j in range(K)] for r in range(K) if all(Bm[r,K+p]==0 for p in range(n))]
    res=dict(n=n,c=c,seed=seed,K=K,kerdim=len(ker),t_lll=round(tl,1))
    def scan(vs,tag):
        V=np.array(vs); hits=sum(is_switch(L,core,v) for v in V)
        nm=(V*V).sum(1); res[tag+'_min_norm2']=int(nm.min()); res[tag+'_direct']=int(hits)
        # pairwise +- among the 60 shortest
        idx=np.argsort(nm)[:60]; ph=0
        for a in range(len(idx)):
            for b in range(a+1,len(idx)):
                for s in (1,-1):
                    if is_switch(L,core,V[idx[a]]+s*V[idx[b]]): ph+=1
        res[tag+'_pair']=ph
        sw=[v for v in V if is_switch(L,core,v)]
        res[tag+'_ternary']=int(sum(np.all(np.abs(v)<=1) for v in V))
    scan(ker,'lll')
    Km=IntegerMatrix.from_matrix(ker); t=time.time()
    BKZReduction(Km)(BKZ.Param(block_size=beta,max_loops=4))
    res['t_bkz']=round(time.time()-t,1)
    scan([[Km[r,j] for j in range(K)] for r in range(Km.nrows)],'bkz%d'%beta)
    return res
if __name__=='__main__':
    for n in map(int,sys.argv[1].split(',')):
        for c in map(float,sys.argv[2].split(',')):
            for s in range(int(sys.argv[3])): print(json.dumps(attack(n,c,s)),flush=True)
