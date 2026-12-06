import subprocess, math, sys, json, numpy as np
from scipy.stats import chi2 as C2
from b2lib import *
out=[]
for (n,c,seed,M) in [(18,6.0,5,int(1e8)),(15,6.0,4,int(1e8)),(21,6.0,11,int(1e8))]:
    rng,L,masks,order=make(n,c,seed); W,P=greedy(masks,order); assert len(L)<=128
    covers,_,_=enumerate_covers(W,L,masks,n,10**6,60); lf,_,_=weights(L,n,covers,0)
    inp=f"{len(L)} {W}\n"+"\n".join(map(str,masks))+"\n"
    r=subprocess.run(['./sim',str(M),str(seed)],input=inp,capture_output=True,text=True).stdout.strip().split("\n")
    cnt={}
    for ln in r[:-1]:
        lo,hi,k=map(int,ln.split()); ids=tuple(j for j in range(len(L)) if (lo if j<64 else hi)>>(j%64)&1); cnt[ids]=k
    hits=int(r[-1].split()[1])
    e=np.exp(lf)*M; o=np.array([cnt.get(cv,0) for cv in covers]); X=float(((o-e)**2/e).sum())
    d=dict(n=n,c=c,seed=seed,M=M,Z=len(covers),hits=hits,exp_hits=float(e.sum()),chi2=X,df=len(covers),p=float(C2.sf(X,len(covers))),
           max_rel_dev=float(np.max(np.abs(o/e-1))), non_cover_outputs=len(set(cnt)-set(covers)))
    print(d,flush=True); out.append(d)
json.dump(out,open('validate_c.json','w'),indent=1)
