"""Focused timed test, 1-bit keys, optional dual rail. Cells per key b: rail r in (1,) or (1,0).
Rail r holds gain base + (k_b if r==1 else 1-k_b) on its key port (src E); rail 1 also has aux (src s_b) gain G;
every rail has garble (src B) gain Gb. Threshold th, cap C. Honest read of b forces {E, s_b}; output = spike of rail 1 of b.
Present rules (decoupled while in present):
 none  : no present (atomic-like)
 fixed : a firing cell is decoupled for D ticks
 learn : a firing cell is decoupled for D ticks AND a writing cell is decoupled for kappa*(#writes) ticks
Adversary: each tick forces any subset of {E,s0,s1,Bf} or waits; observes spikes of every key cell."""
import itertools, sys
from collections import deque
def run(params, rails, rule, D, kappa, maxnodes=400000):
    C,base,G,Gb,th = params
    KEYS=[(0,0),(0,1),(1,0),(1,1)]
    ACTS=[frozenset()]+[frozenset(c) for r in range(1,5) for c in itertools.combinations(["E","s0","s1","Bf"],r)]
    cells=[(b,r) for b in (0,1) for r in rails]
    def init(k):
        st=[]
        for b,r in cells:
            key=base+(k[b] if r==1 else 1-k[b])
            st.append((key, G if r==1 else 0, Gb, 0))   # gains + present timer
        return tuple(st)
    def tick(st,F):
        B="Bf" in F or ("s0" in F and "s1" in F)
        resp=[]; out=[]
        for (b,r),(gk,ga,gg,tm) in zip(cells,st):
            if tm>0: resp.append(None); out.append((gk,ga,gg,tm-1)); continue
            pul=[]
            if "E" in F: pul.append(0)
            if r==1 and ("s%d"%b) in F: pul.append(1)
            if B: pul.append(2)
            g=[gk,ga,gg]
            if not pul: resp.append(None); out.append((gk,ga,gg,0)); continue
            if sum(g[i] for i in pul)>=th:
                resp.append(1); out.append((gk,ga,gg, D if rule in ("fixed","learn") else 0)); continue
            resp.append(0); w=0
            for i in pul:
                if g[i]<C: g[i]+=1; w+=1
            out.append((g[0],g[1],g[2], kappa*w if rule=="learn" else 0))
        return tuple(resp),tuple(out)
    def outbit(resp,b): return resp[cells.index((b,1))]
    if not all(outbit(tick(init(k),frozenset(["E","s%d"%b]))[0],b)==k[b] for k in KEYS for b in (0,1)): return "honest-fail"
    root=(tuple(KEYS),tuple(init(k) for k in KEYS),None)
    expand={}; q=deque([root]); seen={root}
    while q:
        node=q.popleft(); ks,sts,rev=node; acts=[]
        for F in ACTS:
            res=[tick(s,F) for s in sts]; resp=[x for x,_ in res]; new=[y for _,y in res]
            fun=lambda b: all(len({rr for k,rr in zip(ks,resp) if k[b]==v})<=1 for v in (0,1))
            groups={}
            for k,rr,y in zip(ks,resp,new): groups.setdefault(rr,[]).append((k,y))
            if len(groups)>1:
                if rev is None:
                    cands=[b for b in (0,1) if fun(b)]
                    if not cands: acts.append("FAIL"); continue
                elif not fun(rev): acts.append("FAIL"); continue
                else: cands=[rev]
            else: cands=[rev]
            if len(groups)==1 and all(a==c for a,c in zip(sts,new)): continue
            gl=[]
            for it in groups.values():
                ch=[(tuple(k for k,_ in it),tuple(y for _,y in it),c) for c in cands]
                for c in ch:
                    if c not in seen:
                        seen.add(c); q.append(c)
                        if len(seen)>maxnodes: return "too big"
                gl.append(ch)
            acts.append(gl)
        expand[node]=acts
    bad=set(); changed=True
    while changed:
        changed=False
        for node,acts in expand.items():
            if node in bad: continue
            for a in acts:
                if a=="FAIL" or any(all(c in bad for c in ch) for ch in a): bad.add(node); changed=True; break
    return "SAFE" if root not in bad else "broken"
if __name__=="__main__":
    designs=[(2,1,1,2,3),(3,2,1,2,4),(3,1,2,3,4),(2,1,1,3,3),(3,2,1,4,4),(3,1,2,4,4)]
    for p in designs:
        for rails in [(1,),(1,0)]:
            row=[]
            for rule,D,kappa in [("none",0,0),("fixed",1,0),("fixed",2,0),("learn",1,1),("learn",1,2),("learn",2,2)]:
                row.append(f"{rule}D{D}k{kappa}:{run(p,rails,rule,D,kappa)}")
            print(p,"dual" if len(rails)==2 else "single"," ".join(row),flush=True)
