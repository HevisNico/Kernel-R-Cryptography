# random lived orders at larger k: every sampled (writer assignment) must lie in the DP's reachable-static set
import random, os
from common import *
os.environ.pop('GAMMA',None)
rng=random.Random(11); tot=0; miss=0
for name,(mode,t,C,s) in RULES.items():
    for rep in range(10):
        n=12; k=16 if mode<2 else 10
        L=curriculum(n,k,s,rng); D=[rng.choice([1,2]) for _ in L]
        out=run_oc(fmt(n,k,mode,t,C,rep,L,D),dump=True)
        dp=set(tuple(int(c) for c in l.split()[2]) for l in out.splitlines() if l.startswith('A'))
        seen=set()
        for _ in range(3000):
            perm=list(enumerate(L)); rng.shuffle(perm)
            ch={i:rng.choice([1,2]) for i in range(k)}
            a,g=sim(n,perm,t,C,mode,D,ch); seen.add(a)
        tot+=1; bad=len(seen-dp); miss+=bad>0
        if rep==0: print(name,'dp reachable-static',len(dp),'distinct sampled',len(seen),'outside dp',bad,flush=True)
print('instances',tot,'with sampled outside dp',miss)
