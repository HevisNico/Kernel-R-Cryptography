import random, math, numpy as np, sys
from collections import Counter
from b2lib import *
n,c,seed,M=18,6.0,5,int(sys.argv[1])
rng, L, masks, order = make(n, c, seed); W,P=greedy(masks,order)
covers,_,_=enumerate_covers(W,L,masks,n,10**6,60); lf,_,_=weights(L,n,covers,0)
# independent estimator: continuous-time MC of E_t[prod_e (1-min_{N(e)} t)]
Wl=[p for p in range(n) if W>>p&1]
res=[]
for cv,l in zip(covers,lf):
    owner={}
    for k,j in enumerate(cv):
        for p in L[j]: owner[p]=k
    Ns=[sorted({owner[p] for p in L[e] if p in owner}) for e in range(len(L)) if e not in cv]
    T=np.random.default_rng(1).random((200000,len(cv)))
    logv=np.zeros(T.shape[0])
    for N in Ns: logv+=np.log1p(-T[:,N].min(axis=1))
    est=np.exp(logv).mean(); res.append(math.log(est)-l)
res=np.array(res); print("contMC - DP (log): mean",res.mean(),"sd",res.std(),"max",np.abs(res).max())
cnt=Counter(); idx=list(range(len(L))); r=random.Random(int(sys.argv[2]))
for _ in range(M):
    r.shuffle(idx); w2,p2=greedy(masks,idx)
    if w2==W: cnt[tuple(sorted(p2))]+=1
for k,(cv,l) in enumerate(zip(covers,lf)):
    e=math.exp(l)*M; z=(cnt[cv]-e)/math.sqrt(e)
    if abs(z)>2: print(k,f"{e:.1f}",cnt[cv],f"{z:+.2f}")
zs=[(cnt[cv]-math.exp(l)*M)/math.sqrt(math.exp(l)*M) for cv,l in zip(covers,lf)]
from scipy.stats import chi2 as C2
X=sum(z*z for z in zs); print("chi2",X,"df",len(zs),"p",C2.sf(X,len(zs)),"hits",sum(cnt.values()),"exp",math.fsum(math.exp(l) for l in lf)*M)
