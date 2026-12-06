import sys,json,random
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lib import instance,kernel,count_covers
from scan import solve_chunked
from multiprocessing import Pool
import scan; scan.WALL=20
def job(a):
    n,ratio,rep=a
    rng=random.Random(n*1000003+int(ratio*100)*101+rep)
    W,ins,P=instance(n,int(round(ratio*n)),rng)
    kp,kl,kc=kernel(W,ins)
    d=dict(n=n,ratio=ratio,rep=rep,W=len(W),inside=len(ins),P=len(P),kports=kp,kles=kl,kcomp=kc)
    if n<=75:
        c,capped=count_covers(W,ins,node_cap=300000); d.update(ncov=c,capped=capped)
    r,c,dt=solve_chunked(W,ins); d.update(sat=r,conf=c,time=round(dt,2))
    return d
done={(d['n'],d['ratio'],d['rep']) for d in map(json.loads,open('res_60_75_90_120_180_240.jsonl'))}
jobs=[(n,r,i) for n in [60,75,90,120,180,240] for r in [1.5,1.75,2.0,2.25,2.5] for i in range(6)]
jobs+=[(60,1.5+0.25*j,i) for j in range(19) for i in range(6)]+[(75,r,i) for r in (5.75,6.0) for i in range(6)]+[(120,r,i) for r in (4.25,4.5) for i in range(6)]
jobs=[a for a in dict.fromkeys(jobs) if a not in done]
with Pool(4) as p, open('res_60_75_90_120_180_240.jsonl','a') as f:
    for d in p.imap_unordered(job,jobs): f.write(json.dumps(d)+'\n'); f.flush()
