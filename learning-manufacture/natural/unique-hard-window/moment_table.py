import random, math, numpy as np
from fm import phi_ann, phi_deg
from fin import E_ann_terms, lse
def inst(n,c,seed):
    rng=random.Random(seed); k=int(round(c*n))
    L=list({tuple(sorted(rng.sample(range(n),3))) for _ in range(k)})
    order=L[:]; rng.shuffle(order); used=set(); P=0
    for T in order:
        if not (set(T)&used): used|=set(T); P+=1
    ins=sum(1 for T in L if set(T)<=used)
    return len(used), ins-P
xs=np.linspace(0.3,0.999,700)
print("| c | |W|/n | delta_nat | phi*_ann | phi*_deg | E[Z] n=120 | 240 | 480 | 960 | 1500 | 3000 |")
for c in [3.0,3.2,3.35,3.5,3.6,3.65,3.7,4.0]:
    ws=[];ds=[]
    for s in range(6):
        N,M=inst(6000,c,777+s); ws.append(N/6000); ds.append(M/N)
    om,d=np.mean(ws),np.mean(ds)
    pa=phi_ann(xs,d).max(); pdg=max(phi_deg(x,d) for x in np.linspace(0.5,0.99,50))
    Es=[]
    for n in [120,240,480,960,1500,3000]:
        N=3*round(om*n/3); M=round(d*N); Es.append(math.exp(lse(list(E_ann_terms(N,M).values()))))
    print(f"| {c} | {om:.4f} | {d:.3f} | {pa:+.4f} | {pdg:+.4f} | "+" | ".join(f"{e:.3g}" for e in Es)+" |",flush=True)
