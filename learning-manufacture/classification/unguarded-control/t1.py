import random,sys
from capped import *
for (t,C) in [(1,1),(2,1),(2,2),(3,2),(4,2),(5,2),(3,1),(6,2)]:
  for n in [30,60]:
    for c in [3,4,5]:
      rng=random.Random(1000*t+100*C+n+c)
      L,g,wr,lived=instance(n,c,t,C,rng)
      fr,nd=order_probe(n,L,g,t,C,random.Random(5),50)
      r=solve(n,L,g,t,C,10**6,60)
      print(t,C,n,c,'probe',fr,nd,r['res'],r['verified'],r['conflicts'],r['time'],r['rounds'],r['ncl'],flush=True)
