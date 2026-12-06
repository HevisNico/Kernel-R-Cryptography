# GF(2) even covers (kernel of M mod 2 on the 2-core) + direct check + local-search repair to a +-1 switch.
import sys, json, time, random, math
from common import inst, two_core, verify
def gf2_kernel(n,L,core):
    K=len(core); rows=[0]*n
    for j,i in enumerate(core):
        for p in L[i]: rows[p]|=1<<j
    piv=[]; R=[]
    for r in rows:
        for (pc,pr) in zip(piv,R):
            if r>>pc&1: r^=pr
        if r:
            pc=(r&-r).bit_length()-1
            R=[x^r if x>>pc&1 else x for x in R]; piv.append(pc); R.append(r)
    pivset=set(piv); basis=[]
    for f in range(K):
        if f in pivset: continue
        v=1<<f
        for pc,pr in zip(piv,R):
            if pr>>f&1: v|=1<<pc
        basis.append(v)
    return basis
def sparsify(B,rounds=3):
    B=sorted(B,key=lambda x:bin(x).count('1'))
    for _ in range(rounds):
        ch=False
        for a in range(len(B)):
            for b in range(len(B)):
                if a!=b:
                    y=B[a]^B[b]
                    if bin(y).count('1')<bin(B[a]).count('1'): B[a]=y; ch=True
        if not ch: break
    return B
def direct_switch(n,L,core,S):
    idx=[j for j in range(len(core)) if S>>j&1]; inc={}
    for j in idx:
        for p in L[core[j]]: inc.setdefault(p,[]).append(j)
    if any(len(v)!=2 for v in inc.values()): return False
    col={}; adj={j:[] for j in idx}
    for a,b in inc.values(): adj[a].append(b); adj[b].append(a)
    for s in idx:
        if s in col: continue
        col[s]=1; st=[s]
        while st:
            u=st.pop()
            for w in adj[u]:
                if w not in col: col[w]=-col[u]; st.append(w)
                elif col[w]==col[u]: return False
    A=[core[j] for j in idx if col[j]==1]; B=[core[j] for j in idx if col[j]==-1]
    return verify(L,A,B)
def repair(n,L,core,x0,steps,rng,T0=1.0):
    K=len(core); x=list(x0); P=[0]*n; N=[0]*n
    lp=[L[i] for i in core]
    for j in range(K):
        for p in lp[j]:
            if x[j]==1: P[p]+=1
            elif x[j]==-1: N[p]+=1
    def pe(a,b): return abs(a-b)+3*max(0,a-1)+3*max(0,b-1)
    E=sum(pe(P[p],N[p]) for p in range(n)); nz=sum(1 for v in x if v)
    for t in range(steps):
        if E==0 and nz>0:
            A=[core[j] for j in range(K) if x[j]==1]; B=[core[j] for j in range(K) if x[j]==-1]
            return t, verify(L,A,B)
        T=T0*(1-t/steps)+0.05
        j=rng.randrange(K); nv=rng.choice([v for v in (-1,0,1) if v!=x[j]])
        if nv==0 and nz==1 and x[j]!=0: continue
        d=0
        for p in lp[j]:
            a,b=P[p],N[p]; old=pe(a,b)
            if x[j]==1: a-=1
            elif x[j]==-1: b-=1
            if nv==1: a+=1
            elif nv==-1: b+=1
            d+=pe(a,b)-old
        if d<=0 or rng.random()<math.exp(-d/T):
            for p in lp[j]:
                if x[j]==1: P[p]-=1
                elif x[j]==-1: N[p]-=1
                if nv==1: P[p]+=1
                elif nv==-1: N[p]+=1
            nz+=(nv!=0)-(x[j]!=0); x[j]=nv; E+=d
    return steps, False
def attack(n,c,seed,starts=10,steps=200000):
    L=inst(n,c,seed); core=two_core(n,L); rng=random.Random(seed)
    t=time.time(); B=sparsify(gf2_kernel(n,L,core)); w=sorted(bin(b).count('1') for b in B)
    res=dict(n=n,c=c,seed=seed,K=len(core),kerdim=len(B),w_min=w[0],w_med=w[len(w)//2],
             direct=sum(direct_switch(n,L,core,b) for b in B),t_kernel=round(time.time()-t,1))
    rep=0; base=0
    for s in range(starts):
        b=B[s%len(B)]; x0=[(rng.choice((1,-1)) if b>>j&1 else 0) for j in range(len(core))]
        st,ok=repair(n,L,core,x0,steps,rng); rep+=ok
        j=rng.randrange(len(core)); x1=[0]*len(core); x1[j]=1
        st,ok=repair(n,L,core,x1,steps,rng); base+=ok
    res.update(repair_ok=rep,baseline_ok=base,starts=starts,steps=steps)
    return res
if __name__=='__main__':
    for n in map(int,sys.argv[1].split(',')):
        for c in map(float,sys.argv[2].split(',')):
            for s in range(int(sys.argv[3])): print(json.dumps(attack(n,c,s,starts=int(sys.argv[4]))),flush=True)
