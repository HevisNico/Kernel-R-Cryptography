"""Robust degree-conditioned second moment (configuration model), log-space inner Legendre transform."""
import numpy as np, sys
from scipy.optimize import minimize, minimize_scalar
from scipy.special import logsumexp
from smdeg import grid, conf_part
class Deg2:
    def __init__(s,d):
        s.d=d; D1,D2,D3,Pw=grid(3*d)
        s.lP=np.log(Pw); s.D=[D1,D2,D3]
        s.lw=np.where(D1*D2*D3>0,np.log(np.maximum(D1*D2*D3,1)),-1e4)
        s.ld=[np.where(D>0,np.log(np.maximum(D,1)),-1e4) for D in s.D]
        s.ldd=[np.where(D>1,np.log(np.maximum(D*(D-1),1)),-1e4) for D in s.D]
    def lnR(s,u):
        return sum(np.logaddexp(u+s.ld[i],s.ldd[i]) for i in range(3))
    def L1(s,x):
        def f(t):
            lz=np.logaddexp(0,t+s.lw); return np.exp(logsumexp(s.lP+np.log(lz+1e-300)))*0+np.sum(np.exp(s.lP)*lz)-t*x
        return minimize_scalar(f,bounds=(-60,30),method='bounded',options={'xatol':1e-11}).fun
    def phi(s,x): return s.L1(x)/3+conf_part([x/3],s.d)
    def L2(s,a,aR,rho,t0):
        P=np.exp(s.lP)
        def f(t):
            tb,tR,u=t
            lR=s.lnR(u)
            terms=np.stack([np.zeros_like(s.lw),np.log(2)+tb+s.lw,tR+lR])
            lz=logsumexp(terms,axis=0)
            val=np.sum(P*lz)-tb*2*a-tR*aR-u*rho
            pb=np.exp(terms[1]-lz); pR=np.exp(terms[2]-lz)
            dlR=sum(np.exp(u+s.ld[i]-np.logaddexp(u+s.ld[i],s.ldd[i])) for i in range(3))
            g=np.array([np.sum(P*pb)-2*a,np.sum(P*pR)-aR,np.sum(P*pR*dlR)-rho])
            return val,g
        r=minimize(f,t0,jac=True,method='L-BFGS-B',bounds=[(-80,40)]*3,options={'maxiter':1000,'gtol':1e-12,'ftol':1e-15})
        return r.fun,r.x
    def Psi(s,a,aR,rho,t0=np.zeros(3)):
        sc=rho/9; q=aR/3; k=a/3+q-sc
        if a<=0 or aR<=0 or 2*a+aR>=1 or rho<=0 or rho>=3*aR or k<=0: return -np.inf,t0
        L,t=s.L2(a,aR,rho,t0)
        return L/3+conf_part([sc,k,k],s.d),t
def run(d):
    S=Deg2(d)
    r=minimize_scalar(lambda x:-S.phi(x),bounds=(0.4,0.995),method='bounded',options={'xatol':1e-9}); x=r.x; p=-r.fun
    st={'t':np.zeros(3)}
    def neg(z):
        v,t=S.Psi(*z,st['t'])
        if np.isfinite(v): st['t']=t; return -v
        return 10.0
    ri=minimize_scalar(lambda rho: neg([x*(1-x),x*x,rho]),bounds=(1e-3,3*x*x-1e-3),method='bounded',options={'xatol':1e-9})
    best=(ri.fun,[x*(1-x),x*x,ri.x])
    for z0 in [best[1],[0.10,0.75,1.0],[0.16,0.62,0.5]]:
        st['t']=np.zeros(3)
        rr=minimize(neg,z0,method='Nelder-Mead',options={'xatol':1e-8,'fatol':1e-12,'maxiter':350})
        if rr.fun<best[0]: best=(rr.fun,list(rr.x))
    return d,x,p,-ri.fun,ri.x,-best[0],best[1]
if __name__=="__main__":
    from multiprocessing import Pool
    ds=[float(v) for v in sys.argv[1].split(',')]
    with Pool(4) as pool:
        for d,x,p,vi,rhoi,vb,zb in pool.imap(run,ds):
            print(f"d={d}: 2phi_deg*={2*p:+.6f} (x*={x:.4f}, indep a=x(1-x)={x*(1-x):.4f}, aR=x^2={x*x:.4f}) | Psi_deg indep={vi:+.6f} (rho={rhoi:.4f}) | max Psi_deg={vb:+.6f} at a,aR,rho={np.round(zb,4)} | excess={vb-2*p:+.2e} | indep-2phi={vi-2*p:+.2e}",flush=True)
