"""PC-over-GF(2) measurements for arbitrary k-ary predicates, using ../pc-degree/pc (M4RI closure).
modes:  refute PRED DELTA N COUNT DMAX   -> minimal PC degree on random unsat instances
        planted PRED DELTA N D COUNT      -> degree-D closure on planted instances: codim, linear facts
PRED: xorand | maj5 | HEX:k (truth table, bit x = P(x), x_i = bit i)"""
import sys, os, random, json
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'pc-degree')); import driver
from pysat.solvers import Cadical153
def table(pred):
    if pred=='xorand': return 5,[ (a&1)^(a>>1&1)^(a>>2&1)^((a>>3&1)&(a>>4&1)) for a in range(32)]
    if pred=='maj5': return 5,[int(bin(a).count('1')>=3) for a in range(32)]
    h,k=pred.split(':'); k=int(k); tt=int(h,16); return k,[(tt>>a)&1 for a in range(1<<k)]
def axioms(S,y,k,T):
    polys=[]
    for Sj,yj in zip(S,y):
        c=[1 if T[a]!=yj else 0 for a in range(1<<k)]
        for i in range(k):
            for a in range(1<<k):
                if a>>i&1: c[a]^=c[a^(1<<i)]
        polys.append([(1,sum(1<<Sj[i] for i in range(k) if a>>i&1)) for a in range(1<<k) if c[a]])
    return polys
def unsat(n,S,y,k,T):
    s=Cadical153()
    for Sj,yj in zip(S,y):
        for a in range(1<<k):
            if T[a]!=yj: s.add_clause([-(v+1) if a>>i&1 else v+1 for i,v in enumerate(Sj)])
    r=not s.solve(); s.delete(); return r
mode=sys.argv[1]; pred=sys.argv[2]; k,T=table(pred); delta=float(sys.argv[3]); n=int(sys.argv[4]); m=int(round(delta*n))
if mode=='refute':
    cnt,dmax=int(sys.argv[5]),int(sys.argv[6]); seed=n*7919; done=0
    while done<cnt:
        seed+=1; rng=random.Random(seed); S=[rng.sample(range(n),k) for _ in range(m)]; y=[rng.randrange(2) for _ in range(m)]
        if not unsat(n,S,y,k,T): continue
        P=axioms(S,y,k,T); d0=max(bin(mk).count('1') for t in P for c,mk in t); res=None
        for d in range(d0,dmax+1):
            r=driver.run_pc(2,n,d,P,3_000_000,"pc",0)
            if r is None: res=f">{d-1}(size)"; break
            if r["pc"]=="1": res=d; break
        else: res=f">{dmax}"
        print(pred,'refute','Delta',delta,'n',n,'axdeg',d0,'PCdeg',res,flush=True); done+=1
else:
    D,cnt=int(sys.argv[5]),int(sys.argv[6])
    for t in range(cnt):
        rng=random.Random(5_000_000+1000*n+t); S=[rng.sample(range(n),k) for _ in range(m)]; x=[rng.randrange(2) for _ in range(n)]
        y=[T[sum(x[v]<<i for i,v in enumerate(Sj))] for Sj in S]
        r=driver.run_pc(2,n,D,axioms(S,y,k,T),3_000_000,"pc",0)
        if r is None: print(pred,'planted n',n,'d',D,'too big'); break
        print(pred,'planted','Delta',delta,'n',n,'d',D,'codim',int(r["N"])-int(r["rank"]),'linear_facts',r["pivdeg"].split(",")[1],'of',n,'secs',r['secs'],flush=True)
