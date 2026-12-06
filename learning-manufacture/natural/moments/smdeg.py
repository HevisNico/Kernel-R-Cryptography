"""Degree-conditioned (configuration model) first and second moments, planted model, port degrees iid Poisson(3*delta)
in the decoy hypergraph D, P an independent fixed partition. Exponents per port of W."""
import numpy as np
from scipy.optimize import minimize
from scipy.stats import poisson
def grid(lam,K=None):
    if K is None: K=int(lam+12*np.sqrt(lam)+10)
    k=np.arange(K); pk=poisson.pmf(k,lam); pk/=pk.sum()
    D1=k[:,None,None]*np.ones((1,K,K)); D2=k[None,:,None]*np.ones((K,1,K)); D3=k[None,None,:]*np.ones((K,K,1))
    Pw=(pk[:,None,None]*pk[None,:,None]*pk[None,None,:])
    m=Pw>1e-13
    return D1[m],D2[m],D3[m],Pw[m]
def lnfact_lead(v):  # v ln v - v  (per-N leading part, N ln N bookkeeping done separately)
    return v*np.log(v)-v if v>0 else 0.0
def conf_part(Ks, d):
    """Ks: list of block counts per port (k_i) whose (3k)!/k! factors appear; K=sum distinct hyperedges"""
    K=sum(Ks); out=0.0
    for k in Ks:
        if k>0: out += k*(2*np.log(k)+3*np.log(3)-2)
    out += d*np.log(d)-(d-K)*np.log(d-K)-K
    out += (3*d-3*K)*np.log(3*d-3*K)-3*d*np.log(3*d)+3*K
    return out
class Deg:
    def __init__(s,d,wsample=None):
        s.d=d
        if wsample is None:
            D1,D2,D3,Pw=grid(3*d)
        else:
            D1,D2,D3,Pw=wsample
        s.Pw=Pw; s.w=D1*D2*D3
        s.l1=np.log(np.maximum(D1,1e-300)); s.l2=np.log(np.maximum(D2,1e-300)); s.l3=np.log(np.maximum(D3,1e-300))
        s.D=(D1,D2,D3)
    def L1(s,x):
        f=lambda t: np.sum(s.Pw*np.log1p(np.exp(t[0])*s.w))-t[0]*x
        r=minimize(f,[0.0],method='BFGS'); return r.fun
    def phi(s,x):
        return s.L1(x)/3 + conf_part([x/3],s.d)
    def L2(s,a1,a2,aR,rho,t0=None):
        """(1/m) ln coefficient: types B1,B2 weight w; R weight prod(e^u d + d(d-1)); rho = common ports per P triple"""
        D1,D2,D3=s.D; w=s.w
        def f(t):
            t1,t2,tR,u=t
            eu=np.exp(u)
            R=(eu*D1+D1*(D1-1))*(eu*D2+D2*(D2-1))*(eu*D3+D3*(D3-1))
            Z=1+np.exp(t1)*w+np.exp(t2)*w+np.exp(tR)*R
            val=np.sum(s.Pw*np.log(Z))-t1*a1-t2*a2-tR*aR-u*rho
            # gradient
            gw=s.Pw/Z
            g1=np.sum(gw*np.exp(t1)*w)-a1; g2=np.sum(gw*np.exp(t2)*w)-a2
            gR=np.sum(gw*np.exp(tR)*R)-aR
            dlnR=eu*(D1/np.maximum(eu*D1+D1*(D1-1),1e-300)+D2/np.maximum(eu*D2+D2*(D2-1),1e-300)+D3/np.maximum(eu*D3+D3*(D3-1),1e-300))
            gu=np.sum(gw*np.exp(tR)*R*dlnR)-rho
            return val,np.array([g1,g2,gR,gu])
        r=minimize(f,np.zeros(4) if t0 is None else t0,jac=True,method='L-BFGS-B',options={'maxiter':500,'gtol':1e-11})
        return r.fun,r.x
    def Psi(s,a1,a2,aR,rho,t0=None):
        if min(a1,a2,aR,rho)<=0 or a1+a2+aR>=1 or rho>=3*aR: return -np.inf,None
        L,t=s.L2(a1,a2,aR,rho,t0)
        sc=rho/9; q=aR/3; k1=a2/3+q-sc; k2=a1/3+q-sc
        return L/3+conf_part([sc,k1,k2],s.d),t
def run(d):
    S=Deg(d)
    xs=np.linspace(0.3,0.99,70); ph=[S.phi(x) for x in xs]; i=int(np.argmax(ph))
    from scipy.optimize import minimize_scalar
    r=minimize_scalar(lambda x:-S.phi(x),bounds=(max(0.3,xs[i]-0.02),min(0.995,xs[i]+0.02)),method='bounded')
    x=r.x; p=-r.fun
    # symmetric maximisation over (a, aR, rho), a1=a2=a
    cache={'t':None}
    def neg(z):
        a1,a2,aR,rho=z
        v,t=S.Psi(a1,a2,aR,rho,cache['t'])
        if t is not None: cache['t']=t
        return -v if np.isfinite(v) else 1e3
    z0=[x*(1-x),x*(1-x),x*x,3*x*x*0.4]
    best=None
    for z in [z0,[0.13,0.13,0.69,0.9],[0.15,0.15,0.66,0.6],[0.12,0.14,0.68,1.0]]:
        cache['t']=None
        rr=minimize(neg,z,method='Nelder-Mead',options={'xatol':1e-7,'fatol':1e-10,'maxiter':4000})
        if best is None or rr.fun<best.fun: best=rr
    # independent point: a=x(1-x), aR=x^2, maximise over rho only
    cache['t']=None
    ri=minimize_scalar(lambda rho: neg([x*(1-x),x*(1-x),x*x,rho]),bounds=(1e-4,3*x*x-1e-4),method='bounded')
    return d,x,p,-ri.fun,ri.x,-best.fun,best.x
if __name__=="__main__":
    import sys
    from multiprocessing import Pool
    ds=[float(v) for v in sys.argv[1].split(',')]
    with Pool(4) as pool:
        for d,x,p,vi,rhoi,vb,zb in pool.map(run,ds):
            print(f"d={d}: 2phi_deg*={2*p:+.5f} (x*={x:.3f}) | Psi_deg indep={vi:+.5f} (rho={rhoi:.3f}) | max Psi_deg={vb:+.5f} at a1,a2,aR,rho={np.round(zb,4)} | excess={vb-2*p:+.5f}",flush=True)
