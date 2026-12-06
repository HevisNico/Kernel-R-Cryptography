"""Re-audit of the spike-level one-time memory. For design (C,base,G,Gb,th) and 1-bit keys, test the one-time condition
against adversaries of increasing power:
 A spike: force any subset of sources {E,s0,s1,Bf}, observe K spikes (the claim)
 B +inject: may also inject an integer sub-threshold current x in 1..C into either K cell during a lesson
 C +synapse: may pulse any subset of each K cell's ports directly (no sources)
"""
import itertools, sys
from functools import lru_cache
KEYS=[(0,0),(0,1),(1,0),(1,1)]
def build(params, mode):
    C,base,G,Gb,th=params
    qs=[]
    SRC=["E","s0","s1","Bf"]
    for r in range(1,5):
        for F in itertools.combinations(SRC,r):
            F=set(F); B="Bf" in F or ("s0" in F and "s1" in F)
            a={"E":"E" in F,"s0":"s0" in F,"s1":"s1" in F,"B":B}
            pulses=[[i for i,s in enumerate(["E","s%d"%b,"B"]) if a[s]] for b in (0,1)]
            injs=[(0,0)]
            if mode=="inject": injs=[(x0,x1) for x0 in range(C+1) for x1 in range(C+1)]
            for inj in injs: qs.append((pulses,inj))
    if mode=="synapse":
        subs=[[]]+[list(c) for r in range(1,4) for c in itertools.combinations(range(3),r)]
        qs=[([p0,p1],(0,0)) for p0 in subs for p1 in subs if p0 or p1]
    return qs
def q(st,Q,params):
    C,base,G,Gb,th=params; pulses,inj=Q; st=list(st); resp=[]
    for b in (0,1):
        o=3*b; pul=[o+i for i in pulses[b]]
        if not pul and inj[b]==0: resp.append(None); continue
        s=sum(st[i] for i in pul)+inj[b]
        if s>=th: resp.append(1)
        else:
            resp.append(0)
            for i in pul:
                if st[i]<C: st[i]+=1
    return tuple(resp),tuple(st)
def onetime(params,mode):
    C,base,G,Gb,th=params; qs=build(params,mode)
    init={k:(base+k[0],G,Gb,base+k[1],G,Gb) for k in KEYS}
    @lru_cache(None)
    def rec(ks,sts,rev):
        for Q in qs:
            res=[q(s,Q,params) for s in sts]; resp=[r for r,_ in res]; new=[g for _,g in res]
            fun=lambda b: all(len({r for k,r in zip(ks,resp) if k[b]==v})<=1 for v in (0,1))
            groups={}
            for k,r,g in zip(ks,resp,new): groups.setdefault(r,[]).append((k,g))
            if len(groups)>1:
                if rev is None:
                    cands=[b for b in (0,1) if fun(b)]
                    if not cands: return False
                elif not fun(rev): return False
                else: cands=[rev]
            else: cands=[rev]
            if len(groups)==1 and all(x==y for x,y in zip(sts,new)): continue
            for r,items in groups.items():
                if not any(rec(tuple(k for k,_ in items),tuple(g for _,g in items),c) for c in cands): return False
        return True
    return rec(tuple(KEYS),tuple(init[k] for k in KEYS),None)
for p in [(2,1,1,2,3),(3,2,1,2,4),(4,3,3,4,7)]:
    print(p, {m: onetime(p,m) for m in ["spike","inject","synapse"]})
