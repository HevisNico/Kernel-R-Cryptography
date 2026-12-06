import itertools, sys, threading
sys.setrecursionlimit(1000000); threading.stack_size(512*1024*1024)
src=open('timed.py').read().split("inprog=set()")[0]
src=src.replace("rule, d, D = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])","rule, d, D = 'fixed', 1, 1")
src=src.replace("if len(sys.argv) > 4:","if False:")
def run(params, rule_, d_, D_):
    g={}; exec(src, g)
    g['C'],g['base'],g['G'],g['Gb'],g['th']=params; g['rule'],g['d'],g['D']=rule_,d_,D_
    tick,init,obsv,KEYS,ACTS=g['tick'],g['init'],g['obsv'],g['KEYS'],g['ACTS']
    hon=all(obsv(tick(init(k),frozenset(["E","s%d"%b]))[0])[b]==k[b] for k in KEYS for b in (0,1))
    if not hon: return None
    for b in (0,1):
        if len({obsv(tick(init(k),frozenset(["E","s%d"%b]))[0])[1-b] for k in KEYS})>1: return None
    memo={}; inprog=set()
    def rec(ks,sts,rev):
        key=(ks,sts,rev)
        if key in memo: return memo[key]
        if key in inprog: return True
        inprog.add(key); ok=True
        for F in ACTS:
            res=[tick(s,F) for s in sts]; resp=[obsv(r) for r,_ in res]; new=[x for _,x in res]
            fun=lambda b: all(len({r for k,r in zip(ks,resp) if k[b]==v})<=1 for v in (0,1))
            groups={}
            for k,r,x in zip(ks,resp,new): groups.setdefault(r,[]).append((k,x))
            if len(groups)>1:
                if rev is None:
                    cands=[b for b in (0,1) if fun(b)]
                    if not cands: ok=False; break
                elif not fun(rev): ok=False; break
                else: cands=[rev]
            else: cands=[rev]
            if len(groups)==1 and all(a==c for a,c in zip(sts,new)): continue
            if not all(any(rec(tuple(k for k,_ in it),tuple(x for _,x in it),c) for c in cands) for it in groups.values()):
                ok=False; break
        inprog.discard(key); memo[key]=ok; return ok
    return rec(tuple(KEYS),tuple(init(k) for k in KEYS),None)
def main():
    res={}
    for rule_,d_,D_ in [("fixed",9,1),("fixed",9,2),("fixed",1,1),("fixed",1,3),("fixed",2,4),("recover",1,0),("recover",9,0)]:
        ok=[]
        for C in (2,3,4):
            for base in range(C):
                for G in range(C+1):
                    for Gb in range(C+1):
                        for th in range(1,3*C+2):
                            r=run((C,base,G,Gb,th),rule_,d_,D_)
                            if r: ok.append((C,base,G,Gb,th))
        print(rule_,"d",d_,"D",D_,"designs passing:",len(ok),ok[:8],flush=True)
t=threading.Thread(target=main); t.start(); t.join()
