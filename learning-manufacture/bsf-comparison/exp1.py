# Order dependence of the final state.
import numpy as np, json, sys, itertools
from bsf import Instance
M=10; TH=5; DL=1
NORD=64; NINST=20
def converge(inst, rng, cap=300):
    J=inst.J0.copy(); 
    for ep in range(cap):
        ch=False
        for mu in rng.permutation(inst.P):
            Jold=J[inst.S[mu]].copy()
            inst.step(J,mu,0)
            if (J[inst.S[mu]]!=Jold).any(): ch=True
        if not ch: return J, ep, True
    return J, cap, False
def learned(inst,J):
    h=inst.X@J
    return np.mean(np.where(inst.sigma==1, h>=TH+DL, h<=TH-DL))  # with margin
out=[]
protos=[('q1_E1',1.0,1),('q1_conv',1.0,None),('q0.5_E4',0.5,4),('q0.1_E20',0.1,20)]
for N in [50,100,200]:
  for lam in [0.25,0.5,1,2,3,4,6]:
    P=max(2,int(round(lam*N/M)))
    for name,q,E in protos:
      dep=0; ndist=[]; ham=[]; phit=[]; lr=[]; nconv=0
      for k in range(NINST):
        seed=hash((N,lam,name,k))%(2**31)
        seed=int(N*100000+int(lam*100)*100+k)  # deterministic
        inst=Instance(N,P,M,TH,DL,q=q,epochs=E or 1,seed=seed)
        rng=np.random.default_rng(seed+7)
        finals=[]
        for o in range(NORD+1):
            if E is None:
                J,ep,c=converge(inst,rng); nconv+=c
            else:
                J=inst.run(inst.random_seq(rng))
            finals.append(J.tobytes())
        ref=finals[0]
        phit.append(np.mean([f==ref for f in finals[1:]]))
        d=len(set(finals)); ndist.append(d); dep+= d>1
        A=np.array([np.frombuffer(f,np.int8) for f in finals[:20]])
        ham.append(np.mean([np.sum(A[i]!=A[j]) for i,j in itertools.combinations(range(20),2)])/N)
        lr.append(learned(inst,np.frombuffer(ref,np.int8)))
      r=dict(N=N,lam=lam,P=P,proto=name,frac_dep=dep/NINST,mean_distinct=float(np.mean(ndist)),
             p_hit=float(np.mean(phit)),ham_frac=float(np.mean(ham)),learned=float(np.mean(lr)),
             conv=(nconv/(NINST*(NORD+1)) if E is None else None))
      print(json.dumps(r),flush=True); out.append(r)
json.dump(out,open('exp1.json','w'),indent=1)
