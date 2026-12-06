# SAT recovery cost scaling: q=1 single pass (and optional stochastic multi-epoch)
import numpy as np, json, sys, time
from multiprocessing import Pool
from bsf import Instance
from satenc import solve
M=int(sys.argv[2]) if len(sys.argv)>2 else 10
TH=M/2; DL=0.1*M
BUDGET=int(sys.argv[3]) if len(sys.argv)>3 else 500000
def job(a):
    N,lam,k,q,E,th,dl=a
    P=int(round(lam*N/M)) if lam*N/M%1<0.01 or True else 0; seed=int(1_000_000+N*1000+int(lam*10)*20+k)
    inst=Instance(N,P,M,th,dl,q=q,epochs=E,seed=seed); inst.plant(np.random.default_rng(seed+3))
    r=solve(inst,budget=BUDGET)
    ok=None; same=None
    if r['res']:
        ok=bool((inst.run(r['seq'])==inst.Jf).all()); same=bool(list(r['seq'])==list(inst.true_order))
    return dict(N=N,lam=lam,P=P,k=k,q=q,E=E,theta=th,delta=dl,seed=seed,res=r['res'],conflicts=r['conflicts'],
                time=round(r['time'],2),nvars=r['nvars'],ncl=r['ncl'],verified=ok,same_as_true=same)
if __name__=='__main__':
    tag=sys.argv[1]
    if tag=='main':
        jobs=[(N,lam,k,1.0,1,TH,DL) for lam in [0.5,1,2,3,4,6] for N in [40,80,120,160,240,320] for k in range(8)]
    elif tag=='big':
        jobs=[(N,lam,k,1.0,1,TH,DL) for (lam,N) in [(0.5,480),(0.5,640),(1,480)] for k in range(6)]
    elif tag=='sens':
        jobs=[(N,lam,k,1.0,1,th,dl) for (th,dl) in [(4,1),(6,1),(5,0),(5,2)] for lam in [1,4] for N in [40,80] for k in range(6)]
    elif tag=='fixP':
        jobs=[(int(round(24*M/lam)),lam,k,1.0,1,TH,DL) for lam in [0.25,0.5,1,2,3,4,6] for k in range(8)]
    elif tag=='stoch':
        jobs=[(N,lam,k,0.5,3,TH,DL) for lam in [0.5,1,3] for N in [40,80] for k in range(6)]
    jobs.sort(key=lambda a:a[0]*a[1])
    with Pool(int(sys.argv[4]) if len(sys.argv)>4 else 3) as p:
        out=[]
        for r in p.imap_unordered(job,jobs):
            print(json.dumps(r),flush=True); out.append(r)
    json.dump(out,open(f'exp3_{tag}_m{M}.json','w'),indent=1)
