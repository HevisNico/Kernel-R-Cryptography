"""Annealed second moment, planted G(N,M) model. Per-port exponent Psi of E[#ordered pairs (C1,C2)]."""
import numpy as np
from scipy.optimize import minimize
from fm import phi_ann
def xlogx(v): return np.where(v>0, v*np.log(np.maximum(v,1e-300)), 0.0)
def g(y): return -(1-y)*np.log(1-y)-y
def partterm(k,d): return xlogx(k)*0 + (k*np.log(np.maximum(9*k*k*6*d/(2*np.e**2),1e-300)) if k>0 else 0.0)
def Psi(aA,a1,a2,aR,s,d):
    """a* = fractions of P triples (sum 1): kept by both / C1 only / C2 only / neither. s = common decoys per port."""
    q=aR/3; b1=a1/3; b2=a2/3
    if min(aA,a1,a2,aR)<0 or s<0 or s>q: return -np.inf
    H4=-(xlogx(aA)+xlogx(a1)+xlogx(a2)+xlogx(aR))
    Hc= 3*q*(-(xlogx(s/q)+xlogx(1-s/q))) if q>0 else 0
    k1=b2+q-s; k2=b1+q-s; K=s+k1+k2
    if K>=d: return -np.inf
    return H4/3 + Hc + partterm(s,d)+partterm(k1,d)+partterm(k2,d) + d*g(K/d)
def best(d,starts=40,rng=np.random.default_rng(0),xmin=0.0):
    def unpack(z):
        e=np.exp(z[:4]); a=e/e.sum(); s=a[3]/3/(1+np.exp(-z[4])); return a,s
    f=lambda z: -Psi(*unpack(z)[0],unpack(z)[1],d)
    bestv=-np.inf;bz=None
    for i in range(starts):
        z0=rng.normal(size=5)*2
        r=minimize(f,z0,method='Nelder-Mead',options={'xatol':1e-9,'fatol':1e-12,'maxiter':20000})
        if -r.fun>bestv: bestv=-r.fun; bz=r.x
    a,s=unpack(bz); return bestv,a,s
if __name__=="__main__":
    xs=np.linspace(0.01,0.999,2000)
    for d in [2.2,2.47,2.82,3.27,4.0]:
        p=phi_ann(xs,d); i=np.argmax(p); x=xs[i]
        v,a,s=best(d)
        # independent point
        ai=((1-x)**2,x*(1-x),x*(1-x),x*x)
        ss=np.linspace(1e-6,x*x/3-1e-6,4000); vi=[Psi(*ai,t,d) for t in ss]; j=int(np.argmax(vi))
        print(f"d={d}: 2*phi*={2*p[i]:+.5f} (x*={x:.3f}) | Psi at indep pt={vi[j]:+.5f} (s={ss[j]:.4f}, x^2/(9d)={x*x/(9*d):.4f}) | global max Psi={v:+.5f} at a={np.round(a,3)}, s={s:.4f}")
