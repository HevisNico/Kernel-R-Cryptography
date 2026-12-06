# t=3,C=3: S = (3-regular graph as lessons: vertex -> its 3 incident edges/ports) + j isolated lessons.
# Search an alternative 2-degenerate S' with the same final state (counts), so that g is genuine.
import random, itertools, os
from common import *
def degen_ok(S,t):
    S=list(S)
    while S:
        f=None
        for T in S:
            d=sum(len(set(T)&set(U)) for U in S if U is not T)
            if d<=t-1: f=T;break
        if f is None: return False
        S.remove(f)
    return True
def search(graph_edges, nv, j, rng, tries=200000):
    E=graph_edges; ne=len(E)
    lessons=[tuple(sorted(e for e in range(ne) if v in E[e])) for v in range(nv)]
    Z=[tuple(range(ne+3*i, ne+3*i+3)) for i in range(j)]
    n=ne+3*j; need={p:2 for p in range(ne)}; need.update({p:1 for p in range(ne,n)})
    S=lessons+Z
    for _ in range(tries):
        rem=dict(need); Sp=[]
        ok=True
        while any(rem.values()):
            ports=[p for p in rem if rem[p]>0]
            if len(ports)<3: ok=False;break
            T=tuple(sorted(rng.sample(ports,3)))
            if T in Sp: ok=False;break
            Sp.append(T)
            for p in T: rem[p]-=1
        if ok and degen_ok(Sp,3) and not set(Sp)>=set(S): return n,S,Sp
    return None
rng=random.Random(1)
K4=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
prism=[(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)]
for nm,E,nv in (('K4',K4,4),('prism',prism,6)):
    for j in (1,2):
        r=search(E,nv,j,rng)
        if not r: print(nm,j,'no alternative found'); continue
        n,S,Sp=r
        cur=S+[T for T in Sp if T not in S]
        os.environ['TARGET']=str(len(S)); os.environ['GAMMA']='1'
        out=run_oc(fmt(n,len(cur),0,3,3,0,cur,[1]*len(cur)))
        print(nm,'j=',j,'n=',n,'S=',S,"S'=",Sp,[l for l in out.splitlines() if l[0]=='T'])
