"""Twins vs replayer on the REAL R cell (archive/reciprocal engine, CELL.md laws).
Input: 6 pulse pairs; port 0 at T_k (T_k random), port 2 at T_k + 0.98 + U(0, 0.10) (the secret instant: the window where
the main fire cuts port 0's ERROR section). Readout: remainder rho_0 = (z_0 - z_0(birth)) mod 0.6, plus readout noise sigma.
Twins: same instants, per-port parameters (C, L_m, L_s, L_e, M) perturbed by fabrication mismatch eps (relative sd).
Eve: replays instants quantised to resolution delta, on a perturbed cell (E) and on a perfect nominal cell (E0)."""
import numpy as np, sys
from base import *
from multiprocessing import Pool
q=0.6
def one(args):
    seed, eps, delta, sigma = args
    rng=np.random.default_rng(seed)
    T=np.cumsum(2.6+rng.uniform(0,.3,6))-2.0; U=T+0.98+rng.uniform(0,.10,6)
    arr=[list(T),[],list(U)]
    arrE=[list(np.round(T/delta)*delta),[],list(np.round(U/delta)*delta)]
    try:
        ra=rho(arr,device(eps,rng),40)[0][0]; rb=rho(arr,device(eps,rng),40)[0][0]
        re=rho(arrE,device(eps,rng),40)[0][0]; re0=rho(arrE,device(0,rng),40)[0][0]
    except Exception as e:
        return None
    return [np.mod(x+sigma*rng.standard_normal(),q) for x in (ra,rb,re,re0)]
def mi(x,y,bins=12):
    hx=np.floor(x/q*bins).astype(int)%bins; hy=np.floor(y/q*bins).astype(int)%bins
    j=np.zeros((bins,bins)); np.add.at(j,(hx,hy),1); j/=j.sum()
    px=j.sum(1,keepdims=True); py=j.sum(0,keepdims=True); nz=j>0
    return float((j[nz]*np.log2(j[nz]/(px@py)[nz])).sum())
rng=np.random.default_rng(5)
def mic(x,y): return mi(x,y)-mi(x,rng.permutation(y))
if __name__=="__main__":
    M=1500
    print("eps    delta   | H(rho)  I(A;B)  I(A;E)  I(A;E0) | secrecy   (failed sims)")
    with Pool(4) as pool:
        for eps in [0.0,0.001,0.003,0.01]:
            for delta in [0.0005,0.005,0.05]:
                res=pool.map(one,[(1000*i+7,eps,delta,0.001) for i in range(M)])
                ok=np.array([r for r in res if r is not None])
                a,b,e,e0=ok.T
                Iab,Iae,Iae0=mic(a,b),mic(a,e),mic(a,e0)
                print(f"{eps:<6} {delta:<7} | {mi(a,a):6.2f}  {Iab:6.2f}  {Iae:6.2f}  {Iae0:6.2f}  | {Iab-max(Iae,Iae0):+.2f}   ({M-len(ok)})",flush=True)
