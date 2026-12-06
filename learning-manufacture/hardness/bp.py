"""Kill test 2: belief propagation with decimation on planted regular exact cover.
Messages as ratios: factor(port)->triple h = 1/sum(r of other triples at that port); triple->factor r = prod(h from its other ports).
Decimate: pick active triple with largest marginal R, set it to 1, remove its ports and all triples touching them; unit-propagate
ports with a single remaining triple; fail if a port has no triple left."""
import sys, random, time, math, numpy as np
from planted import gen
def bp_decimate(n, L, iters=60, damp=0.5, rng=None, frac=0.02):
    active=set(range(len(L))); uncovered=set(range(n))
    inc=[set() for _ in range(n)]
    for j,T in enumerate(L):
        for e in T: inc[e].add(j)
    def take(j):
        for e in L[j]:
            if e not in uncovered: return False
        for e in L[j]:
            uncovered.discard(e)
            for k in list(inc[e]):
                active.discard(k)
                for e2 in L[k]: inc[e2].discard(k)
        return True
    def propagate():
        changed=True
        while changed:
            changed=False
            for e in list(uncovered):
                if e not in uncovered: continue
                if len(inc[e])==0: return False
                if len(inc[e])==1:
                    j=next(iter(inc[e]))
                    if not take(j): return False
                    changed=True
        return True
    if not propagate(): return False
    while uncovered:
        act=sorted(active)
        r={(j,e):1.0 for j in act for e in L[j] if e in uncovered}
        h={k:1.0 for k in r}
        for _ in range(iters):
            for e in uncovered:
                ks=inc[e]; s=sum(r[(k,e)] for k in ks)
                for k in ks:
                    o=s-r[(k,e)]
                    newh=1.0/o if o>1e-300 else 1e300
                    h[(k,e)]=damp*h[(k,e)]+(1-damp)*newh
            for j in act:
                es=[e for e in L[j] if e in uncovered]
                for e in es:
                    p=1.0
                    for e2 in es:
                        if e2!=e: p*=h[(j,e2)]
                    r[(j,e)]=min(p,1e300)
        R={j:math.prod(h[(j,e)] for e in L[j] if e in uncovered) for j in act}
        k=max(1,int(frac*len(uncovered)/3))
        for j in sorted(act,key=lambda j:-R[j])[:k]:
            if j in active:
                if not take(j): return False
        if not propagate(): return False
    return True
if __name__=="__main__":
    d=int(sys.argv[1]); ns=[int(x) for x in sys.argv[2].split(",")]; reps=int(sys.argv[3])
    rng=random.Random(9)
    for n in ns:
        ok=0; ts=[]
        for _ in range(reps):
            L=gen(n,d,rng); t0=time.time(); ok+=bp_decimate(n,L); ts.append(time.time()-t0)
        print(f"BP d={d} n={n:4d}: solved {ok}/{reps}  median s {sorted(ts)[len(ts)//2]:.1f}",flush=True)
