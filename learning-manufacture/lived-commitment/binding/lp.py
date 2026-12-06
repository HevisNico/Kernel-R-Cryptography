# LP relaxation on the 2-core: x=u-w, u,w in [0,1]; M u = M w; M u <= 1 (each port <=1 positive);
# u_j+w_j<=1; normalisation u_{l0}=1; minimise sum(u+w) (L1 support proxy). Check integrality / rounding.
import sys, json, time, numpy as np, random
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack, vstack, identity
from common import inst, two_core, verify
def lp_try(n,c,seed,nl0=20):
    L=inst(n,c,seed); core=two_core(n,L); K=len(core)
    rows=[];cols=[]
    for j,i in enumerate(core):
        for p in L[i]: rows.append(p); cols.append(j)
    M=csr_matrix((np.ones(len(rows)),(rows,cols)),shape=(n,K))
    Aeq=hstack([M,-M]); Aub=vstack([hstack([M,csr_matrix((n,K))]),hstack([identity(K),identity(K)])])
    r=random.Random(seed); res=dict(n=n,c=c,seed=seed,integral=0,frac=0,round_ok=0,support=[],tried=0)
    for l0 in r.sample(range(K),min(nl0,K)):
        e=np.zeros(2*K); e[l0]=1
        sol=linprog(np.ones(2*K),A_ub=Aub,b_ub=np.ones(n+K),A_eq=vstack([Aeq,csr_matrix(e)]),b_eq=np.r_[np.zeros(n),1],bounds=(0,1),method='highs')
        res['tried']+=1
        if sol.status!=0: continue
        x=sol.x[:K]-sol.x[K:]
        res['support'].append(int((np.abs(x)>1e-7).sum()))
        isint=np.all(np.minimum(np.abs(x),np.abs(np.abs(x)-1))<1e-7)
        xr=np.rint(x); A=[core[j] for j in range(K) if xr[j]==1]; B=[core[j] for j in range(K) if xr[j]==-1]
        ok=verify(L,A,B)
        res['integral']+=int(isint); res['frac']+=int(not isint); res['round_ok']+=int(ok)
        if isint: res.setdefault('int_vals',[]).append(sorted(set(np.round(x,6))))
    res['support_med']=float(np.median(res['support'])) if res['support'] else None; del res['support']
    return res
if __name__=='__main__':
    for n in map(int,sys.argv[1].split(',')):
        for c in [3,4,5,6,8]:
            for s in range(int(sys.argv[2])):
                t=time.time(); r=lp_try(n,c,s); r['time']=round(time.time()-t,1); print(json.dumps(r),flush=True)
