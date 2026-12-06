import sys, time, statistics as st
from lib import *
from pysat.solvers import Cadical153
for ratio in [3,4,5]:
  for n in [60,90,120,180,240,360]:
    rows=[]
    for s in range(4):
        I=Inst(n,ratio*n,1000*ratio+10*n+s)
        deg=[len(x) for x in I.inc]
        r=propagate(I.w,I.les,I.inc)
        rows.append((I.w,I.m,I.m/I.w,len(r[1]) if r else -1, len(r[0]) if r else -1, sum(not c for c in r[2])))
    print(ratio,n,[ (a,b,round(c,2),d,e,f) for a,b,c,d,e,f in rows],flush=True)
