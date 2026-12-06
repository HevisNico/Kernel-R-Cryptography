"""Same neuron-level, spike-only adversary, m-bit keys sharing the sources E, s0, s1, B. Check one design exhaustively."""
import itertools, sys
from functools import lru_cache
C,base,G,Gb,th = [int(x) for x in sys.argv[1].split(",")]; m=int(sys.argv[2])
KB=list(itertools.product([0,1],repeat=m)); KEYS=[(a,b) for a in KB for b in KB]
SRC=["E","s0","s1","Bf"]; FS=[frozenset(c) for r in range(1,5) for c in itertools.combinations(SRC,r)]
def q(st,F):
    B="Bf" in F or ("s0" in F and "s1" in F); a={"E":"E" in F,"s0":"s0" in F,"s1":"s1" in F,"B":B}
    st=list(st); resp=[]
    for i in range(m):
        for b in (0,1):
            o=6*i+3*b; ports=[(o,"E"),(o+1,"s%d"%b),(o+2,"B")]
            pul=[j for j,s in ports if a[s]]
            if not pul: resp.append(None); continue
            s=sum(st[j] for j in pul)
            if s>=th: resp.append(1)
            else:
                resp.append(0)
                for j in pul:
                    if st[j]<C: st[j]+=1
    return tuple(resp),tuple(st)
init={k:tuple(v for i in range(m) for v in (base+k[0][i],G,Gb,base+k[1][i],G,Gb)) for k in KEYS}
@lru_cache(None)
def rec(ks,sts,rev):
    for F in FS:
        res=[q(s,F) for s in sts]; resp=[r for r,_ in res]; new=[g for _,g in res]
        def fun_of(b): return all(len({r for k,r in zip(ks,resp) if k[b]==v})<=1 for v in KB)
        groups={}
        for k,r,g in zip(ks,resp,new): groups.setdefault(r,[]).append((k,g))
        if len(groups)>1:
            if rev is None:
                cands=[b for b in (0,1) if fun_of(b)]
                if not cands: return False
            else:
                if not fun_of(rev): return False
                cands=[rev]
        else: cands=[rev]
        if len(groups)==1 and all(x==y for x,y in zip(sts,new)): continue
        for r,items in groups.items():
            if not any(rec(tuple(k for k,_ in items),tuple(g for _,g in items),c) for c in cands): return False
    return True
hon=all(tuple(q(init[k],frozenset(["E","s%d"%b]))[0][2*i+b] for i in range(m))==k[b] for k in KEYS for b in (0,1))
print("design",(C,base,G,Gb,th),"m",m,"honest",hon,"one-time vs spike-level adversary:",rec(tuple(KEYS),tuple(init[k] for k in KEYS),None))
