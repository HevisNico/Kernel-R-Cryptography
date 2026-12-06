import pickle,numpy as np,random
from math import lgamma,log
from scipy.stats import ks_2samp,kstest,mannwhitneyu
res=pickle.load(open('taskA.pkl','rb'))
def T(K): return lgamma(K+1)-lgamma(K/3+1)-(K/3)*log(6)
def logEZ(n,d): return lgamma(n+1)-lgamma(n/3+1)-(n/3)*log(6)+n*log(d)+T(n*d-n)-T(n*d)
rng=np.random.default_rng(0)
for n in sorted({k[1] for k in res}):
    if ('P',n) not in res or ('N',n) not in res: continue
    P=res[('P',n)]['out']; N=res[('N',n)]; acc=len(N['out'])/N['tot']; No=N['out']
    zp=np.array([r['Z'] for r in P]); zn=np.array([r['Z'] for r in No])
    # size-biased null: resample null instances with weight Z
    w=zn/zn.sum(); zsb=rng.choice(zn,size=20000,p=w)
    print(f"n={n}: planted inst {len(zp)}, null samples {N['tot']} accepted {len(zn)} rate {acc:.4f} (annealed E[Z]={np.exp(logEZ(n,4)):.4f})")
    print(f"  Z planted: mean {zp.mean():.3f} P(Z=1) {np.mean(zp==1):.3f} max {zp.max()} | null|Z>=1: mean {zn.mean():.3f} P(Z=1) {np.mean(zn==1):.3f} max {zn.max()} | size-biased null mean {zsb.mean():.3f} P(Z=1) {np.mean(zsb==1):.3f}")
    print(f"  KS planted vs null|Z>=1 p={ks_2samp(zp,zn).pvalue:.3g};  KS planted vs size-biased null p={ks_2samp(zp,zsb).pvalue:.3g} (eff. null n={len(zn)})")
    pr=[r['ov_pr'] for r in P if 'ov_pr' in r]; rr=[r['ov_rr'] for r in P if 'ov_rr' in r]; nr_=[r['ov_rr'] for r in No if 'ov_rr' in r]
    rk=[r['rank'] for r in P if 'rank' in r]
    if len(pr)>=5:
        s=f"  overlap (Z>=2 inst): plant-other mean {np.mean(pr):.3f} (N={len(pr)}), rand-rand planted {np.mean(rr):.3f}, rand-rand null {np.mean(nr_) if nr_ else float('nan'):.3f} (N={len(nr_)})"
        s+=f"\n    KS plant-other vs rand-rand(planted) p={ks_2samp(pr,rr).pvalue:.3g}"
        if len(nr_)>=5: s+=f"; plant-other vs null p={ks_2samp(pr,nr_).pvalue:.3g}; rand-rand planted vs null p={ks_2samp(rr,nr_).pvalue:.3g}"
        s+=f"\n    plant PIT rank (U(0,1) if plant exchangeable): mean {np.mean(rk):.3f}, KS vs uniform p={kstest(rk,'uniform').pvalue:.3g}"
        print(s)
