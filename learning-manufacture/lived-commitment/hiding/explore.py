import sys, time, numpy as np
from b2lib import *
n=int(sys.argv[1]); c=float(sys.argv[2])
for i in range(3):
    seed=1000003*n+7919*int(10*c)+i
    rng,L,masks,order=make(n,c,seed); W,P=greedy(masks,order)
    t=time.time(); cov,comp,ins=enumerate_covers(W,L,masks,n,200000,60); te=time.time()-t
    m=len(P); sub=cov[:300]
    t=time.time()
    if m<=22: lf,_,_=weights(L,n,sub,0)
    else: lf=None
    tx=time.time()-t
    t=time.time(); li,se,ess=weights(L,n,sub,1,200,1.0,3); ti=time.time()-t
    msg=f"n={n} c={c} |W|={bin(W).count('1')} m={m} Z={len(cov)} comp={comp} tenum={te:.1f}s  IS: tIS={ti:.2f}s/{len(sub)} se_med={np.median(se):.3f} se_max={se.max():.3f} ess_med={np.median(ess):.0f} spread(logf)={li.max()-li.min():.2f}"
    if lf is not None: msg+=f" texact={tx:.2f}s maxabs(IS-ex)={np.abs(li-lf).max():.3f}"
    print(msg,flush=True)
