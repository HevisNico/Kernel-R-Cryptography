import json,sys,numpy as np,collections
def fit(ns,costs):
    ns=np.array(ns,float); y=np.log2(np.array(costs,float))
    A=np.vstack([ns,np.ones_like(ns)]).T; (s,b),res,_,_=np.linalg.lstsq(A,y,rcond=None)
    r2e=1-((y-A@[s,b])**2).sum()/((y-y.mean())**2).sum()
    X=np.log2(ns); B=np.vstack([X,np.ones_like(X)]).T; (e,b2),_,_,_=np.linalg.lstsq(B,y,rcond=None)
    r2p=1-((y-B@[e,b2])**2).sum()/((y-y.mean())**2).sum()
    return s,r2e,e,r2p
