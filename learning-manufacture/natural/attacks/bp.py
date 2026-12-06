import numpy as np
from lib import *
class BP:
    def __init__(s, les, w):
        s.les=np.array(les); s.m=len(les); s.w=w
        # edges: (j,slot)->port
        s.E=s.les.reshape(-1)  # port of edge e = 3j+slot
    def run(s, alive, covered, iters=200, damp=0.5, r0=None, tol=1e-6, rng=None):
        """alive: bool mask lessons; covered: bool ports already covered. returns log-marginal ratio per lesson"""
        m=s.m; E=s.E
        a3=np.repeat(alive,3)
        r=np.ones(3*m) if r0 is None else r0.copy()   # r_{j->p} ratio for edge
        if rng is not None: r*=np.exp(rng.normal(0,0.1,3*m))
        r[~a3]=0
        for it in range(iters):
            S=np.bincount(E,weights=r,minlength=s.w)
            Sx=S[E]-r           # sum over other lessons at port
            Sx=np.maximum(Sx,1e-300)
            lm=-np.log(Sx).reshape(m,3)   # log m_{p->j} ratio
            tot=lm.sum(1)
            newl=(tot[:,None]-lm).reshape(-1)
            newl=np.clip(newl,-50,50)
            new=np.exp(newl); new[~a3]=0
            # normalise scale per port to avoid drift: not needed (ratios)
            nr=damp*r+(1-damp)*new
            d=np.max(np.abs(np.log((nr+1e-300)/(r+1e-300))[a3])) if a3.any() else 0
            r=nr
            if d<tol: break
        S=np.bincount(E,weights=r,minlength=s.w); Sx=np.maximum(S[E]-r,1e-300)
        lmarg=-np.log(Sx).reshape(m,3).sum(1)
        lmarg[~alive]=-np.inf
        s.last_r=r
        return lmarg, it
