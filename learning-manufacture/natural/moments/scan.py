import math, numpy as np
from fin import E_ann_terms, lse
from fm import phi_ann, phi_deg
from scipy.optimize import brentq
dn={3.0:(0.7705,1.6992),3.25:(0.7812,1.8921),3.5:(0.7892,2.0912),3.75:(0.7914,2.2639),4.0:(0.7982,2.4541),4.5:(0.8094,2.8466),5.0:(0.8175,3.2486)}
xs=np.linspace(0.3,0.999,700)
print("| c | delta_nat | phi_ann* (far max) | x* | lower zero x_lo | phi_deg* | E_ann[Z] at n=60 | 120 | 240 | 480 | 960 | 1920 |")
for c,(om,d) in dn.items():
    pa=phi_ann(xs,d); i=np.argmax(pa)
    pos=np.where(pa>0)[0]; xlo=f"{xs[pos[0]]:.2f}" if len(pos) else "-"
    pdg=max(phi_deg(x,d) for x in np.linspace(0.5,0.99,60))
    Es=[]
    for n in [60,120,240,480,960,1920]:
        N=3*round(om*n/3); M=round(d*N)
        Es.append(math.exp(lse(list(E_ann_terms(N,M).values()))))
    print(f"| {c} | {d:.3f} | {pa[i]:+.4f} | {xs[i]:.3f} | {xlo} | {pdg:+.4f} | "+" | ".join(f"{e:.3g}" for e in Es)+" |")
