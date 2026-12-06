import sys, time, statistics as st, json
from lib import *
from functools import lru_cache
sys.setrecursionlimit(100000)
def count(I, tlim=60):
    w=I.w
    # order ports by degree-ish (BFS order) to make memo effective: use given order
    masks=[sum(1<<e for e in T) for T in I.les]
    byport=[[masks[j] for j in I.inc[p]] for p in range(w)]
    full=(1<<w)-1; memo={}; t0=time.time()
    def rec(cov):
        if cov==full: return 1
        r=memo.get(cov)
        if r is not None: return r
        if len(memo)%20000==0 and time.time()-t0>tlim: raise TimeoutError
        # lowest uncovered port
        x=~cov & (cov+1); p=x.bit_length()-1
        tot=0
        for mk in byport[p]:
            if not mk&cov: tot+=rec(cov|mk)
        memo[cov]=tot; return tot
    return rec(0)
for ratio in [3,4,5]:
  for n in [45,60,75,90]:
    cs=[]
    for s in range(6):
        I=Inst(n,ratio*n,1000*ratio+10*n+s)
        # relabel ports by BFS (reverse Cuthill-McKee-ish) to shrink frontier
        try: c=count(I, 40)
        except TimeoutError: c='TO'
        cs.append(c)
    print(json.dumps(dict(ratio=ratio,n=n,counts=cs)),flush=True)
