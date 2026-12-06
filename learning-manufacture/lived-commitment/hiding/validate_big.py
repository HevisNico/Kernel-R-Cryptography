import random, math, numpy as np, json
from collections import Counter
from b2lib import *
n,c,seed,M=18,6.0,5,4000000
rng, L, masks, order = make(n, c, seed); W,P=greedy(masks,order)
covers,_,_=enumerate_covers(W,L,masks,n,10**6,60); lf,_,_=weights(L,n,covers,0)
cnt=Counter(); idx=list(range(len(L))); r=random.Random(12345)
for _ in range(M):
    r.shuffle(idx); w2,p2=greedy(masks,idx)
    if w2==W: cnt[tuple(sorted(p2))]+=1
zs=[(cnt[cv]-math.exp(l)*M)/math.sqrt(math.exp(l)*M) for cv,l in zip(covers,lf)]
print("chi2",sum(z*z for z in zs),"cells",len(zs),"max|z|",max(map(abs,zs)), "hits",sum(cnt.values()),"exp",np.exp(lf).sum()*M)
json.dump(dict(n=n,c=c,seed=seed,M=M,chi2=sum(z*z for z in zs),cells=len(zs),maxz=max(map(abs,zs))),open('validate_big.json','w'))
