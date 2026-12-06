import random,sys,math
from sim import inst,HW
def covers(W,E,cap=200000):
    W=sorted(W); idx={v:i for i,v in enumerate(W)}
    inc=[[] for _ in W]; ms=[]
    for j,t in enumerate(E):
        m=0
        for v in t: m|=1<<idx[v]
        ms.append(m)
        for v in t: inc[idx[v]].append(j)
    full=(1<<len(W))-1; out=[]
    def rec(used,ch):
        if len(out)>=cap: return
        if used==full: out.append(list(ch)); return
        best=None; free=full&~used
        while free:
            b=free&-free;i=b.bit_length()-1;free^=b
            o=[j for j in inc[i] if not ms[j]&used]
            if best is None or len(o)<len(best):
                best=o
                if len(o)<=1: break
        for j in best: ch.append(j); rec(used|ms[j],ch); ch.pop()
    rec(0,[]); return out
n=int(sys.argv[1]);c=float(sys.argv[2]);reps=int(sys.argv[3])
rng=random.Random(int(sys.argv[4]) if len(sys.argv)>4 else 7)
for r in range(reps):
    L,P,W=inst(n,int(c*n),rng);E=HW(L,W);N=len(W)
    Ps=set(P); pid={j for j,t in enumerate(E) if t in Ps}
    C=covers(W,E)
    ov=[len(pid&set(x))/(N/3) for x in C]
    # backbone: edges in all covers
    from collections import Counter
    cnt=Counter(j for x in C for j in x)
    bb=sum(1 for j,v in cnt.items() if v==len(C))/(N/3)
    # pairwise overlap between random covers
    pw=[]
    for _ in range(200):
        a,b=rng.choice(C),rng.choice(C); pw.append(len(set(a)&set(b))/(N/3))
    print(f"N={N} d'={(len(E)-N/3)/N:.2f} #cov={len(C)} s={math.log(len(C))/N:.3f} ovP={sum(ov)/len(ov):.2f} pairov={sum(pw)/len(pw):.2f} backbone={bb:.2f}")
