import numpy as np
from b2lib import *
for (n,c,i) in [(75,5.0,2),(60,4.0,0),(75,6.0,1)]:
    seed=1000003*n+7919*int(10*c)+i
    rng,L,masks,order=make(n,c,seed); W,P=greedy(masks,order)
    cov,comp,ins=enumerate_covers(W,L,masks,n,200000,60); sub=cov[:60]
    lf,_,_=weights(L,n,sub,0)
    print(n,c,i,"m",len(P),"Z",len(cov),"spread exact",lf.max()-lf.min())
    for g in [0.5,1,2,3,4,6]:
        for S in [200,1000]:
            li,se,ess=weights(L,n,sub,1,S,g,5)
            d=li-lf
            print(f"  g={g} S={S} bias={d.mean():+.3f} sd={d.std():.3f} maxabs={np.abs(d).max():.3f} ess_med={np.median(ess):.0f}")
