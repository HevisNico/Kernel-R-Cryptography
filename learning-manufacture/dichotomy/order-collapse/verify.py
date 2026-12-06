# brute force: all orders of the full curriculum (and all dose choices for mode 2) vs the DP's reachable static set
import sys, itertools, random
from common import *
rng=random.Random(7); bad=0; tot=0
for name,(mode,t,C,s) in [(nm,RULES[nm]) for nm in (sys.argv[1].split(",") if len(sys.argv)>1 else RULES)]:
    for rep in range(25):
        n=rng.choice([5,6,7]) if s<4 else rng.choice([7,8]); k=rng.choice([5,6,7]) if mode!=2 else rng.choice([4,5,6])
        L=curriculum(n,k,s,rng); D=[rng.choice([1,2]) for _ in L]
        reach=set()
        idx=list(enumerate(L))
        choices=[None] if mode!=2 else [dict(enumerate(c)) for c in itertools.product([1,2],repeat=k)]
        for perm in itertools.permutations(idx):
            for ch in choices:
                a,g=sim(n,perm,t,C,mode,D,ch); reach.add(a)
        out=run_oc(fmt(n,k,mode,t,C,rep,L,D),dump=True)
        dp=set(tuple(int(c) for c in l.split()[2]) for l in out.splitlines() if l.startswith('A'))
        tot+=1
        if dp!=reach: bad+=1; print('MISMATCH',name,rep,len(dp),len(reach))
    print(name,'ok so far, bad=',bad,flush=True)
print('total',tot,'mismatch',bad)
