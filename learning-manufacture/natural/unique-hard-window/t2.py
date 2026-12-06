import time, sys
from pysat.solvers import Cadical153
from common import Inst
n=int(sys.argv[1]); c=float(sys.argv[2]); B=int(sys.argv[3])
for seed in range(3):
    I=Inst(n,c,seed)
    order=sorted(range(I.m), key=lambda j: tuple(I.les[j]))
    s=Cadical153()
    for p in range(I.w):
        l=[order.index(j)+1 for j in I.inc[p]]
        s.add_clause(l)
        for a in range(len(l)):
            for b in range(a+1,len(l)): s.add_clause([-l[a],-l[b]])
    s.conf_budget(B); t=time.time(); r=s.solve_limited(); print(r, s.accum_stats()['conflicts'], time.time()-t)
