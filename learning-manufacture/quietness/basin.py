import sys;sys.path.insert(0,'.')
import warnings;warnings.filterwarnings('ignore')
import random,numpy as np
from sp import *
from scipy.stats import mannwhitneyu
rng=random.Random(3); nr=np.random.default_rng(3)
def bp_from(m,PJ,PS,r0,iters=2000,damp=0.5):
    r=r0.copy(); r[m]=0; h=np.ones((m+1,3))
    for it in range(iters):
        R=r[PJ,PS]; S=R.sum(1,keepdims=True); hn=1.0/np.maximum(S-R,1e-300)
        hnew=np.ones((m+1,3)); hnew[PJ,PS]=hn; h=damp*h+(1-damp)*hnew
        rn=np.stack([h[:,1]*h[:,2],h[:,0]*h[:,2],h[:,0]*h[:,1]],1); rn[m]=0; r=np.nan_to_num(np.minimum(rn,1e100),nan=1)
    Rj=np.minimum(h[:m,0]*h[:m,1]*h[:m,2],1e200); return Rj/(1+Rj)
for d in [4,5]:
  for n in [240,960]:
    L,P=gen_planted(n,d,rng); st=Inst(n,L); S=State(st); act,PJ,PS=arrays(st,S.act,S.unc); m=len(act)
    lab=np.array([j in P for j in act]).astype(float)
    # BP from random init (log-normal noise sigma 1)
    mg=bp_from(m,PJ,PS,np.exp(nr.standard_normal((m+1,3))))
    print(f"d={d} n={n}: BP random init -> marg mean {mg.mean():.4f} sd {mg.std():.2g}")
    out=[]
    for lam in [0.05,0.1,0.2,0.3,0.4,0.5,0.6,0.8]:
        # SP init: each var with prob lam gets its planted warning (strength 0.9), else random
        u1=nr.random((m+1,3))*0.5; u0=nr.random((m+1,3))*0.5
        k=nr.random(m)<lam
        for i in np.where(k)[0]:
            if lab[i]: u1[i]=0.9;u0[i]=0.05
            else: u0[i]=0.9;u1[i]=0.05
        a1,a0,W1,W0,it,df=sp_run(m,PJ,PS,u1=u1,u0=u0,iters=1000)
        ovs=np.mean((W1>0.5)==(lab>0.5))
        # BP init: ratio r = exp(+-2) on revealed fraction
        r0=np.exp(0.3*nr.standard_normal((m+1,3)))
        r0[:m][k]=np.where(lab[k]>0.5,np.e**3,np.e**-3)[:,None]
        mg=bp_from(m,PJ,PS,r0)
        out.append(f"lam={lam}: SP W1 plant {W1[lab>0.5].mean():.3f}/decoy {W1[lab<0.5].mean():.3f}; BP marg plant {mg[lab>0.5].mean():.3f}/decoy {mg[lab<0.5].mean():.3f}")
    print("   "+"\n   ".join(out),flush=True)
