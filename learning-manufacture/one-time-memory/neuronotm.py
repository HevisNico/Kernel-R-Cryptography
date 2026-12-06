"""Neuron-level adversary with FULL firing observation: it may force any subset of source cells {E, s0, s1, Bf}
(B fires iff forced or both s0,s1 forced) and observes the firing of BOTH key cells. One bit pair (K0, K1).
K_b ports: key (src E) gain base+k_b, aux (src s_b) gain G, garble (src B) gain Gb; threshold th; cap C.
Search parameters for which: honest query {E, s_b} reveals k_b (and K_{1-b}'s firing is key-independent),
and every adaptive strategy satisfies the one-time condition (first informative response depends on one key,
nothing about the other key afterwards)."""
import itertools
from functools import lru_cache
KEYS=[(0,0),(0,1),(1,0),(1,1)]
SRC=["E","s0","s1","Bf"]
FS=[frozenset(c) for r in range(1,5) for c in itertools.combinations(SRC,r)]
def run(params):
    C,base,G,Gb,th=params
    def act(F):
        B = "Bf" in F or ("s0" in F and "s1" in F)
        return {"E":"E" in F,"s0":"s0" in F,"s1":"s1" in F,"B":B}
    def q(st,F):
        a=act(F); st=list(st); resp=[]
        for b in (0,1):
            o=3*b; ports=[(o,"E"),(o+1,"s%d"%b),(o+2,"B")]
            pul=[i for i,s in ports if a[s]]
            if not pul: resp.append(None); continue
            s=sum(st[i] for i in pul)
            if s>=th: resp.append(1)
            else:
                resp.append(0)
                for i in pul:
                    if st[i]<C: st[i]+=1
        return tuple(resp),tuple(st)
    init={k:(base+k[0],G,Gb,base+k[1],G,Gb) for k in KEYS}
    for b in (0,1):
        resp=[q(init[k],frozenset(["E","s%d"%b]))[0] for k in KEYS]
        if not all((r[b]==1)==(k[b]==1) for r,k in zip(resp,KEYS)): return False
        if len({r[1-b] for r in resp})>1: return False
    @lru_cache(None)
    def rec(ks,sts,rev):
        for F in FS:
            res=[q(s,F) for s in sts]; resp=[r for r,_ in res]; new=[g for _,g in res]
            def fun_of(b): return all(len({r for k,r in zip(ks,resp) if k[b]==v})<=1 for v in (0,1))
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
            if len(groups)==1 and all(a==b for a,b in zip(sts,new)): continue
            for r,items in groups.items():
                if not any(rec(tuple(k for k,_ in items),tuple(g for _,g in items),c) for c in cands): return False
        return True
    return rec(tuple(KEYS),tuple(init[k] for k in KEYS),None)
found=[]
for C in (1,2,3,4):
    for base in range(0,C):
        for G in range(0,C+1):
            for Gb in range(0,C+1):
                for th in range(1,3*C+2):
                    p=(C,base,G,Gb,th)
                    if run(p): found.append(p)
print("found",len(found)); print(found[:20])
