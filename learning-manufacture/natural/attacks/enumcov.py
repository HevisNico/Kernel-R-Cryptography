import json,time
from lib import *
from pysat.solvers import Cadical153
for ratio in [3,4,5]:
  for n in [45,60,90]:
    cs=[]
    for s in range(4):
        I=Inst(n,ratio*n,1000*ratio+10*n+s); S=Cadical153(bootstrap_with=cnf(I)); c=0; t0=time.time()
        while c<1000 and time.time()-t0<8 and S.solve():
            c+=1; mdl=S.get_model(); S.add_clause([-v for v in mdl if v>0])
        cs.append(c if c<1000 and time.time()-t0<8 else f">={c}"); S.delete()
    print(json.dumps(dict(ratio=ratio,n=n,counts=cs)),flush=True)
