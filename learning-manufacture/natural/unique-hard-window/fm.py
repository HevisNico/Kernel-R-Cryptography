"""First moment, planted model on W (N ports, m=N/3 triples of P, M=delta*N decoys).
x = fraction of P's triples NOT used by the cover (distance), r = x*m decoys used."""
import numpy as np
from scipy.optimize import brentq, minimize_scalar
from scipy.stats import poisson
def H(x): 
    x=np.clip(x,1e-300,1-1e-16); return -x*np.log(x)-(1-x)*np.log(1-x)
def phi_ann(x,d):
    """G(N,M) planted model (fixed number M of distinct decoys). per port of W."""
    y=x/(3*d)
    return H(x)/3 + x/3*np.log(3*d*x*x/np.e**2) + d*(-(1-y)*np.log(1-y)-y)
def phi_annp(x,d):
    """G(N,p) (binomial) version, no falling-factorial correction: zero at x=1 is delta=e^2/3."""
    return H(x)/3 + x/3*np.log(3*d*x*x/np.e**2)
def degterm(x,lam,wdist=None,K=60):
    """(1/m) ln e_{xm}(w) for w=d1 d2 d3, d iid Poisson(lam) (or given sample wdist): inf_theta E ln(1+theta w) - x ln theta"""
    if wdist is None:
        k=np.arange(K); pk=poisson.pmf(k,lam)
        # distribution of product of 3 iid: do by sampling grid
        W=(k[:,None,None]*k[None,:,None]*k[None,None,:]).ravel(); Pw=(pk[:,None,None]*pk[None,:,None]*pk[None,None,:]).ravel()
        msk=Pw>1e-14; W=W[msk];Pw=Pw[msk]
    else:
        W,Pw=wdist
    f=lambda lt: np.sum(Pw*np.log1p(np.exp(lt)*W)) - x*lt
    res=minimize_scalar(f,bounds=(-40,20),method='bounded',options={'xatol':1e-10})
    return res.fun
def conf_rest(x,d):
    """per port: ln[(3r)!/r!] + ln (M)_r + ln (3M-3r)! - ln (3M)!  (r=xN/3, M=dN), leading order in N, minus N ln N terms cancel"""
    r=x/3; M=d
    # (3r)!/r!: 3r ln(3r) -3r - r ln r + r  = r(2 ln r + 3 ln3 -2) + 2r ln N
    a = r*(2*np.log(r)+3*np.log(3)-2) if r>0 else 0
    # (M)_r = M ln M - M - (M-r)ln(M-r) + (M-r) + r ln N
    b = M*np.log(M) - (M-r)*np.log(M-r) - r
    # (3M-3r)! - (3M)! : (3M-3r)ln(3M-3r)-(3M-3r) - 3M ln 3M + 3M  -3r ln N
    c = (3*M-3*r)*np.log(3*M-3*r) - 3*M*np.log(3*M) + 3*r
    return a+b+c   # N ln N coefficients: 2r + r - 3r = 0 ok
def phi_deg(x,d,wdist=None):
    return degterm(x,3*d,wdist)/3 + conf_rest(x,d)
if __name__=="__main__":
    xs=np.linspace(0.005,0.999,400)
    print("check: degterm with constant degrees vs annealed limit")
    for d in [1.70,2.02,2.47,2.82,3.27]:
        pa=phi_ann(xs,d); pp=phi_annp(xs,d); pdg=np.array([phi_deg(x,d) for x in xs])
        i=np.argmax(pa); j=np.argmax(pdg)
        def lo(p):  # smallest x>0 with p>0
            pos=np.where(p>0)[0]; return xs[pos[0]] if len(pos) else None
        print(f"delta={d}: ann max {pa[i]:+.4f} at x*={xs[i]:.3f} (lower zero {lo(pa)}) | Gnp max {pp.max():+.4f} | deg-cond max {pdg[j]:+.4f} at x*={xs[j]:.3f} (lower zero {lo(pdg)})")
    # thresholds
    f=lambda d,fn: max(fn(x,d) for x in np.linspace(0.01,0.999,300))
    for nm,fn in [("ann G(N,M)",phi_ann),("ann G(N,p)",phi_annp),("deg-conditioned",phi_deg)]:
        print(nm,"delta_1 =",brentq(lambda d: f(d,fn),1.0,6.0,xtol=1e-5))
