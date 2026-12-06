"""Natural ensemble generator (identical to natural/plurality/plural.py make+greedy) and per-instance statistics."""
import random, numpy as np
def make(n,c,seed):
    rng=random.Random(seed); k=int(round(c*n))
    L=list({tuple(sorted(rng.sample(range(n),3))) for _ in range(k)}); L.sort()
    return rng,L
def instance(n,c,seed):
    rng,L=make(n,c,seed)
    order=list(range(len(L))); rng.shuffle(order)
    used=set(); P=[]
    for j in order:
        t=L[j]
        if not (used & set(t)): used|=set(t); P.append(j)
    W=used; Pset=set(P)
    inside=[j for j,t in enumerate(L) if set(t)<=W]
    dec=[j for j in inside if j not in Pset]
    return L,P,W,inside,dec
if __name__=="__main__":
    import sys
    n=int(sys.argv[1])
    for c in [3.0,3.25,3.5,3.75,4.0,4.5,5.0]:
        r=[];wn=[]
        for i in range(6):
            L,P,W,ins,dec=instance(n,c,12345+i)
            r.append(len(dec)/len(W)); wn.append(len(W)/n)
        print(f"c={c}: |W|/n={np.mean(wn):.4f}  decoys in W per W-port delta={np.mean(r):.4f} +- {np.std(r)/np.sqrt(len(r)):.4f}")
