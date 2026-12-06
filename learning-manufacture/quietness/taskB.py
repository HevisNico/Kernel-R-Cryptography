import os
import sys,warnings; warnings.filterwarnings('ignore'); sys.setrecursionlimit(200000)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import random,time,numpy as np,pickle
from multiprocessing import Pool
from sp import *
TL=float(sys.argv[1]) if len(sys.argv)>1 else 30
def job(a):
    d,n,i=a; rng=random.Random(100000*d+10*n+i)
    L,P=gen_planted(n,d,rng)
    st=[]; t=time.time(); sol,rs=sp_solve(n,L,rng,TL,stats=st); tsp=time.time()-t
    oksp=sol is not None and check(n,L,sol); isplant= oksp and frozenset(sol)==P
    t=time.time(); sol2,nodes=bp_dfs(n,L,rng,TL); tbp=time.time()-t
    okbp=sol2 is not None and check(n,L,sol2)
    s0=st[0] if st else {}
    return dict(d=d,n=n,i=i,sp_ok=oksp,sp_t=tsp,sp_restarts=rs,sp_plant=isplant,sp_umax=s0.get('umax'),sp_meanW1=s0.get('meanW1'),
                bp_ok=okbp,bp_t=tbp,bp_nodes=nodes)
if __name__=="__main__":
    jobs=[(d,n,i) for d in [4,5] for n in [60,120,240,480,960] for i in range(5)]
    out=[]
    with Pool(4) as p:
        for r in p.imap_unordered(job,jobs):
            out.append(r); print(r,flush=True)
    pickle.dump(out,open('taskB.pkl','wb'))
