"""Iterative AND-OR fixpoint version (no recursion)."""
import itertools, sys
from collections import deque
src=open('timed.py').read().split("inprog=set()")[0]
src=src.replace("rule, d, D = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])","rule, d, D = 'fixed', 1, 1").replace("if len(sys.argv) > 4:","if False:")
def run(params, rule_, d_, D_, maxnodes=300000):
    g={}; exec(src, g)
    g['C'],g['base'],g['G'],g['Gb'],g['th']=params; g['rule'],g['d'],g['D']=rule_,d_,D_
    tick,init,obsv,KEYS,ACTS=g['tick'],g['init'],g['obsv'],g['KEYS'],g['ACTS']
    if not all(obsv(tick(init(k),frozenset(["E","s%d"%b]))[0])[b]==k[b] for k in KEYS for b in (0,1)): return None
    for b in (0,1):
        if len({obsv(tick(init(k),frozenset(["E","s%d"%b]))[0])[1-b] for k in KEYS})>1: return None
    root=(tuple(KEYS),tuple(init(k) for k in KEYS),None)
    expand={}; q=deque([root]); seen={root}
    while q:
        node=q.popleft(); ks,sts,rev=node; acts=[]
        for F in ACTS:
            res=[tick(s,F) for s in sts]; resp=[obsv(r) for r,_ in res]; new=[x for _,x in res]
            fun=lambda b: all(len({r for k,r in zip(ks,resp) if k[b]==v})<=1 for v in (0,1))
            groups={}
            for k,r,x in zip(ks,resp,new): groups.setdefault(r,[]).append((k,x))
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
                ch=[(tuple(k for k,_ in it),tuple(x for _,x in it),c) for c in cands]
                for c in ch:
                    if c not in seen:
                        seen.add(c); q.append(c)
                        if len(seen)>maxnodes: return "TOOBIG"
                gl.append(ch)
            acts.append(gl)
        expand[node]=acts
    bad=set(); changed=True
    while changed:
        changed=False
        for node,acts in expand.items():
            if node in bad: continue
            for a in acts:
                if a=="FAIL" or any(all(c in bad for c in ch) for ch in a):
                    bad.add(node); changed=True; break
    return root not in bad
if __name__=="__main__":
    for rule_,d_,D_ in [("fixed",9,1),("fixed",9,2),("fixed",1,1),("fixed",1,3),("fixed",2,4),("recover",1,0),("recover",9,0)]:
        ok=[]; big=0
        for C in (2,3,4):
            for base in range(C):
                for G in range(C+1):
                    for Gb in range(C+1):
                        for th in range(1,3*C+2):
                            r=run((C,base,G,Gb,th),rule_,d_,D_)
                            if r=="TOOBIG": big+=1
                            elif r: ok.append((C,base,G,Gb,th))
        print(rule_,"d",d_,"D",D_,"passing:",len(ok),ok[:10],"too big:",big,flush=True)
