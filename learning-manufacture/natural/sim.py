import random, sys, math
from itertools import combinations
def inst(n,k,rng):
    S=set()
    while len(S)<k:
        t=tuple(sorted(rng.sample(range(n),3))); S.add(t)
    L=list(S); rng.shuffle(L)
    cov=set(); P=[]
    for t in L:
        if not (cov & set(t)): P.append(t); cov|=set(t)
    return L,P,cov
def HW(L,W): return [t for t in L if set(t)<=W]
def count_covers(W,E,cap=10**7):
    W=sorted(W); idx={v:i for i,v in enumerate(W)}
    inc=[[] for _ in W]
    masks=[]
    for t in E:
        m=0
        for v in t: m|=1<<idx[v]
        masks.append(m)
        for v in t: inc[idx[v]].append(m)
    full=(1<<len(W))-1
    cnt=[0]
    def rec(used):
        if cnt[0]>=cap: return
        if used==full: cnt[0]+=1; return
        best=None;bl=None
        free=full&~used
        while free:
            b=free&-free; i=b.bit_length()-1; free^=b
            opts=[m for m in inc[i] if not m&used]
            if best is None or len(opts)<len(best):
                best=opts
                if len(opts)<=1: break
        for m in best: rec(used|m)
    rec(0); return cnt[0]
if __name__=="__main__":
    n=int(sys.argv[1]); c=float(sys.argv[2]); reps=int(sys.argv[3])
    rng=random.Random(1)
    for r in range(reps):
        L,P,W=inst(n,int(c*n),rng); E=HW(L,W)
        N=len(W); m=len(E)
        deg=[0]*n
        for t in E:
            for v in t: deg[v]+=1
        d1=sum(1 for v in W if deg[v]==1)
        out=[N/n,(m-N/3)/N, d1/N]
        if N<=90: 
            C=count_covers(W,E); out.append(C); out.append(math.log(C)/N if C>0 else 0)
        print(" ".join(f"{x:.3f}" if isinstance(x,float) else str(x) for x in out))
