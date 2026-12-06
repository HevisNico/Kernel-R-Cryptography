# LP relaxation attack on the 2-core, with integrality check and an LP-guided dive (fix-and-resolve rounding).
import sys, json, time, numpy as np, random
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack, vstack, identity
from common import inst, two_core, verify
def setup(n,c,seed):
    L=inst(n,c,seed); core=two_core(n,L); K=len(core)
    rows=[];cols=[]
    for j,i in enumerate(core):
        for p in L[i]: rows.append(p); cols.append(j)
    M=csr_matrix((np.ones(len(rows)),(rows,cols)),shape=(n,K))
    Aeq=hstack([M,-M]).tocsr(); Aub=vstack([hstack([M,csr_matrix((n,K))]),hstack([identity(K),identity(K)])]).tocsr()
    return L,core,K,Aeq,Aub
def solve(K,n,Aeq,Aub,lb,ub):
    s=linprog(np.ones(2*K),A_ub=Aub,b_ub=np.ones(n+K),A_eq=Aeq,b_eq=np.zeros(n),bounds=list(zip(lb,ub)),method='highs')
    return s.x if s.status==0 else None
def attack(n,c,seed,nl0=30,maxdive=200):
    L,core,K,Aeq,Aub=setup(n,c,seed); r=random.Random(seed)
    out=dict(n=n,c=c,seed=seed,K=K,root_integral=0,dive_ok=0,tried=0,lps=0,int_support=[],found_ports=[])
    for l0 in r.sample(range(K),min(nl0,K)):
        lb=np.zeros(2*K); ub=np.ones(2*K); lb[l0]=1; ub[K+l0]=0; out['tried']+=1
        for step in range(maxdive):
            x=solve(K,n,Aeq,Aub,lb,ub); out['lps']+=1
            if x is None: break
            y=x[:K]-x[K:]; fr=np.minimum(np.abs(y),np.abs(np.abs(y)-1))
            if fr.max()<1e-7:
                yr=np.rint(y); A=[core[j] for j in range(K) if yr[j]==1]; B=[core[j] for j in range(K) if yr[j]==-1]
                if verify(L,A,B):
                    if step==0: out['root_integral']+=1; out['int_support'].append(len(A)+len(B))
                    out['dive_ok']+=1; out['found_ports'].append(3*len(A))
                break
            # fix the fractional var with largest |y| to its sign
            cand=np.where(fr>1e-7)[0]; j=cand[np.argmax(np.abs(y[cand]))]
            if y[j]>0: lb[j]=1; ub[K+j]=0
            else: lb[K+j]=1; ub[j]=0
    return out
if __name__=='__main__':
    ns=list(map(int,sys.argv[1].split(','))); cs=list(map(float,sys.argv[2].split(','))); S=int(sys.argv[3])
    for n in ns:
        for c in cs:
            for s in range(S):
                t=time.time(); o=attack(n,c,s,nl0=int(sys.argv[4]) if len(sys.argv)>4 else 30); o['time']=round(time.time()-t,1); print(json.dumps(o),flush=True)
