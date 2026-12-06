import sys, json, random, time
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lib import instance, kernel, count_covers
from pysat.solvers import Cadical153
from multiprocessing import Pool
BUD=2_000_000; WALL=float(sys.argv[2]) if len(sys.argv)>2 else 50
def solve_chunked(W, inside):
    idx = {e:i for i,e in enumerate(W)}; inc = [[] for _ in W]
    for j,T in enumerate(inside):
        for e in T: inc[idx[e]].append(j+1)
    s = Cadical153()
    for lst in inc:
        s.add_clause(lst)
        for a in range(len(lst)):
            for b in range(a+1,len(lst)): s.add_clause([-lst[a],-lst[b]])
    t0=time.time(); r=None; tot=0
    while True:
        s.conf_budget(100_000); r=s.solve_limited()
        tot=s.accum_stats().get('conflicts',0)
        if r is not None or tot>=BUD or time.time()-t0>WALL: break
    dt=time.time()-t0; s.delete()
    return r, tot, dt
def job(a):
    n,ratio,rep=a
    rng=random.Random(hash((n,int(ratio*100),rep))%(2**31))
    rng=random.Random(n*1000003+int(ratio*100)*101+rep)
    W,ins,P=instance(n,int(round(ratio*n)),rng)
    kp,kl,kc=kernel(W,ins)
    d=dict(n=n,ratio=ratio,rep=rep,W=len(W),inside=len(ins),P=len(P),kports=kp,kles=kl,kcomp=kc)
    if n<=75:
        c,capped=count_covers(W,ins); d.update(ncov=c,capped=capped)
    r,c,dt=solve_chunked(W,ins); d.update(sat=r,conf=c,time=round(dt,2))
    return d
if __name__=='__main__':
    ns=[int(x) for x in sys.argv[1].split(',')]
    ratios=[1.5+0.25*i for i in range(19)]
    reps=int(sys.argv[3]) if len(sys.argv)>3 else 6
    import json as J
    done={(d['n'],d['ratio'],d['rep']) for d in map(J.loads,open('res_60_75_90_120_180_240.jsonl'))}
    jobs=[(n,r,i) for n in ns for r in ratios for i in range(reps)]
    jobs=[a for a in jobs if a not in done and not (a[0]==240 and 3.25<=a[1] and (a[1] not in (5.0,5.5,6.0) or a[2]>=3))]
    jobs.sort(key=lambda a:(-a[0]*(1 if a[1]>=2.5 else 0.1),a[1]))
    with Pool(4) as p, open('res_60_75_90_120_180_240.jsonl','a') as f:
        for d in p.imap_unordered(job,jobs):
            f.write(json.dumps(d)+'\n'); f.flush()
