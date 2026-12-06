"""Survey propagation (y=inf, warning surveys) and BP for exact cover; exactly-one per port, binary var per triple.
Decimation with unit propagation; restarts (SP) and chronological backtracking (BP-DFS)."""
import numpy as np, random, time, sys
from common import gen_planted
class Inst:
    def __init__(s,n,L):
        s.n=n; s.L=L; s.inc=[[] for _ in range(n)]
        for j,T in enumerate(L):
            for e in T: s.inc[e].append(j)
def arrays(st, act, unc):
    """active triples (all ports uncovered) -> padded arrays. Returns idx list, PJ,PS (ports x D) into local var ids."""
    act=sorted(act); loc={j:i for i,j in enumerate(act)}; m=len(act)
    ports=sorted(unc); D=max(1,max(sum(1 for j in st.inc[e] if j in loc) for e in ports))
    PJ=np.full((len(ports),D),m); PS=np.zeros((len(ports),D),int)
    for p,e in enumerate(ports):
        t=0
        for j in st.inc[e]:
            if j in loc:
                PJ[p,t]=loc[j]; PS[p,t]=st.L[j].index(e); t+=1
    return act,PJ,PS
def sp_run(m,PJ,PS,u1=None,u0=None,rng=None,iters=300,damp=0.5,tol=1e-6):
    if u1 is None:
        u1=rng.random((m+1,3))*0.5; u0=rng.random((m+1,3))*0.5
    u1=u1.copy(); u0=u0.copy(); u1[m]=0; u0[m]=0
    o=[(1,2),(0,2),(0,1)]; D=PJ.shape[1]
    for it in range(iters):
        f1=np.empty((m+1,3)); f0=np.empty((m+1,3))
        for s,(a,b) in enumerate(o):
            A=(1-u0[:,a])*(1-u0[:,b]); B=(1-u1[:,a])*(1-u1[:,b]); C=(1-u0[:,a]-u1[:,a])*(1-u0[:,b]-u1[:,b])
            nm=np.maximum(A+B-C,1e-12); f1[:,s]=np.clip((A-C)/nm,0,1); f0[:,s]=np.clip((B-C)/nm,0,1)
        f1[m]=0; f0[m]=1
        F1=f1[PJ,PS]; F0=f0[PJ,PS]; G=1-F1
        N1=np.empty_like(F1); N0=np.empty_like(F1)
        for t in range(D):
            oth=[k for k in range(D) if k!=t]
            p0=np.ones(F1.shape[0]); pg=np.ones(F1.shape[0]); s1=np.zeros(F1.shape[0])
            for k in oth:
                p0*=F0[:,k]; pg*=G[:,k]
                q=F1[:,k].copy()
                for l in oth:
                    if l!=k: q*=G[:,l]
                s1+=q
            Z=np.maximum(pg+s1,1e-12)
            N1[:,t]=np.clip(p0/Z,0,1); N0[:,t]=np.clip(s1/Z,0,1)
        nu1=np.zeros((m+1,3)); nu0=np.zeros((m+1,3))
        nu1[PJ,PS]=N1; nu0[PJ,PS]=N0; nu1[m]=0; nu0[m]=0
        diff=max(np.abs(nu1-u1).max(),np.abs(nu0-u0).max())
        u1=damp*u1+(1-damp)*nu1; u0=damp*u0+(1-damp)*nu0
        if diff<tol: break
    A3=np.prod(1-u0[:m],1); B3=np.prod(1-u1[:m],1); C3=np.prod(1-u0[:m]-u1[:m],1); nm=np.maximum(A3+B3-C3,1e-12)
    return u1,u0,(A3-C3)/nm,(B3-C3)/nm,it,diff
def bp_run(m,PJ,PS,rng,iters=200,damp=0.5,tol=1e-7,noise=0.0):
    r=np.exp(noise*rng.standard_normal((m+1,3))); r[m]=0; h=np.ones((m+1,3))
    for it in range(iters):
        R=r[PJ,PS]; S=R.sum(1,keepdims=True); hn=1.0/np.maximum(S-R,1e-300)
        hnew=np.ones((m+1,3)); hnew[PJ,PS]=hn
        h=damp*h+(1-damp)*hnew
        rn=np.stack([h[:,1]*h[:,2],h[:,0]*h[:,2],h[:,0]*h[:,1]],1); rn[m]=0; rn=np.minimum(rn,1e100)
        rn=np.nan_to_num(rn,nan=1.0)
        diff=np.max(np.abs(np.log(rn[:m]+1e-300)-np.log(r[:m]+1e-300))); r=rn
        if diff<tol: break
    Rj=np.minimum(h[:m,0]*h[:m,1]*h[:m,2],1e200); return np.nan_to_num(Rj/(1+Rj),nan=0.5)
class State:
    def __init__(s,st):
        s.st=st; s.act=set(range(len(st.L))); s.unc=set(range(st.n)); s.sol=[]
        s.cnt={e:len(st.inc[e]) for e in range(st.n)}
    def copy(s):
        c=State.__new__(State); c.st=s.st; c.act=set(s.act); c.unc=set(s.unc); c.sol=list(s.sol); c.cnt=dict(s.cnt); return c
    def remove(s,j):
        s.act.discard(j)
        for e in s.st.L[j]: s.cnt[e]-=1
    def take(s,j):
        if j not in s.act: return False
        s.sol.append(j)
        for e in s.st.L[j]:
            s.unc.discard(e)
            for k in s.st.inc[e]:
                if k in s.act: s.remove(k)
        return True
    def propagate(s):
        while True:
            ch=False
            for e in list(s.unc):
                if e not in s.unc: continue
                c=s.cnt[e]
                if c==0: return False
                if c==1:
                    j=next(k for k in s.st.inc[e] if k in s.act)
                    s.take(j); ch=True
            if not ch: return True
def sp_solve(n,L,rng,tlim,frac=0.02,stats=None):
    st=Inst(n,L); t0=time.time(); restarts=0; nrng=np.random.default_rng(rng.randrange(1<<30))
    while time.time()-t0<tlim:
        S=State(st); ok=S.propagate(); first=True
        while ok and S.unc:
            if time.time()-t0>tlim: return None,restarts
            act,PJ,PS=arrays(st,S.act,S.unc); m=len(act)
            u1,u0,W1,W0,it,df=sp_run(m,PJ,PS,rng=nrng)
            umax=max(u1[:m].max(),u0[:m].max())
            if stats is not None and first: stats.append(dict(umax=float(umax),it=it,diff=float(df),meanW1=float(W1.mean())))
            first=False
            k=max(1,int(frac*m))
            if umax>1e-3:
                score=np.maximum(W1,W0)+1e-9*nrng.random(m)
                order=np.argsort(-score)[:k]
                for i in order:
                    j=act[i]
                    if j not in S.act: continue
                    if W1[i]>=W0[i]: S.take(j)
                    else: S.remove(j)
            else:   # trivial surveys: BP-guided decimation
                mg=bp_run(m,PJ,PS,nrng,noise=0.1)
                order=np.argsort(-(mg+1e-6*nrng.random(m)))[:max(1,k//3)]
                for i in order:
                    j=act[i]
                    if j in S.act: S.take(j)
            ok=S.propagate()
        if ok and not S.unc: return S.sol,restarts
        restarts+=1
    return None,restarts
def bp_dfs(n,L,rng,tlim):
    st=Inst(n,L); t0=time.time(); nrng=np.random.default_rng(rng.randrange(1<<30)); nodes=[0]
    def rec(S):
        if time.time()-t0>tlim: raise TimeoutError
        if not S.propagate(): return None
        if not S.unc: return S.sol
        nodes[0]+=1
        act,PJ,PS=arrays(st,S.act,S.unc); mg=bp_run(len(act),PJ,PS,nrng,noise=0.05)
        j=act[int(np.argmax(mg+1e-9*nrng.random(len(act))))]
        S1=S.copy(); S1.take(j); r=rec(S1)
        if r: return r
        S.remove(j); return rec(S)
    try: return rec(State(st)),nodes[0]
    except TimeoutError: return None,nodes[0]
    except RecursionError: return None,nodes[0]
def check(n,L,sol):
    c=[0]*n
    for j in sol:
        for e in L[j]: c[e]+=1
    return all(x==1 for x in c)
