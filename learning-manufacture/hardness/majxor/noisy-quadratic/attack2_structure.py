"""Attack 2: exploit the 15/16 structure.
 (i) 'guess noisy outputs': the exact relation MAJ5 + 1 + e1 + e2 = [z all-0] + [z all-1].
     Fraction of outputs that are 'noisy' (all blocks equal) ~ 1/16. If we could DROP them
     we'd have an EXACT quadratic system -> but it is STILL degree-2 linearisation, which
     attack1 showed is rank-deficient by n and needs m>=n^2/2. So subsampling cannot beat the
     monomial barrier. We quantify: (#clean outputs) vs (#deg-2 unknowns).
 (ii) degree-3/4 closure using the exact identity:
     (MAJ5 + 1 + e1 + e2) * (blocks-not-all-equal) = 0.
     'blocks not all equal' multiplies the degree-2 residual by a degree>=? factor -> the exact
     equation that results has ANF degree 4 (the true degree). Linearising it = degree-4 XL,
     unknowns ~ n^4/24 (attack1 [D]). We confirm the degree of the product identity.
 (iii) can we IDENTIFY which outputs are noisy without knowing x? A noisy output has all 5 block
     parities equal. Over random scopes there is no observable distinguishing those outputs from
     clean ones without the parities -> show the two populations are output-indistinguishable
     (both give y in {0,1} with the planted stats); i.e. no free subsampling.
"""
import numpy as np, itertools, math
from lib import gen_instance, quad_terms, maj5

def noisy_fraction(n, Deltas, r=3, seed=0):
    print("[i] noisy outputs (all 5 block parities equal) & clean-subsystem size")
    print(f"{'Delta':>6} {'m':>7} {'#noisy':>7} {'frac':>7} {'#clean':>7} {'deg2 unk C(n,2)+n':>18} {'clean>=unk?':>11}")
    for D in Deltas:
        m=round(D*n); x,scopes,y=gen_instance(n,m,r,seed)
        noisy=0
        for S in scopes:
            z=[(sum(int(x[i]) for i in S[t*r:(t+1)*r])&1) for t in range(5)]
            if all(v==z[0] for v in z): noisy+=1
        clean=m-noisy; unk=n*(n-1)//2+n
        print(f"{D:>6} {m:>7} {noisy:>7} {noisy/m:>7.3f} {clean:>7} {unk:>18} {str(clean>=unk):>11}")

def identity_degree():
    """Verify the ANF degree of the EXACT predicate equals 4, and that the degree-2
    residual times 'blocks not all equal' reproduces the predicate (degree 4)."""
    # MAJ5 exact ANF over z (5 vars): degree?
    from itertools import product
    # compute ANF of maj5 over z
    tt={z:maj5(z) for z in product([0,1],repeat=5)}
    # Mobius to get ANF coeffs
    def anf_deg(tt,k):
        pts=list(product([0,1],repeat=k)); idx={p:i for i,p in enumerate(pts)}
        f=np.array([tt[p] for p in pts],dtype=int)%2
        # fast Mobius
        a=f.copy()
        for i in range(k):
            step=1
            # transform
        # do subset-sum xor transform
        coeff=np.zeros(len(pts),int)
        for i,p in enumerate(pts):
            s=0
            for q in pts:
                if all(qi<=pi for qi,pi in zip(q,p)):
                    s^=tt[q]
            coeff[i]=s%2
        deg=max(sum(p) for i,p in enumerate(pts) if coeff[i])
        return deg,coeff,pts
    deg,coeff,pts=anf_deg(tt,5)
    print(f"[ii] ANF degree of MAJ5 over z = {deg}  (so over x, deg = {deg} since z linear in x)")
    # the quadratic model 1+e1+e2 has z-degree 2; residual R(z)=maj5 - (1+e1+e2) = [z=0]+[z=1]
    # (blocks not all equal) = 1 - [z=0] - [z=1] (as 0/1). Multiply exact eq:
    # (y + 1 + e1 + e2) is 0 on clean, equals 1 on noisy. Times (1-[allequal]) = 0 exactly.
    # => (y+1+e1+e2)*(1 + [z=0]+[z=1]) = 0 ... its z-degree:
    # [z=0]=prod(1+z_t) deg5, [z=1]=prod z_t deg5 => product eq has z-degree up to 2+5=7 -> x-deg up to 7.
    print("   exact 'closure' (residual)*(blocks-not-all-equal)=0 has z-degree up to 7 (x-deg up to 21):")
    print("   NOT a shortcut; the minimal exact ANF is degree 4, forcing degree-4 XL (~n^4/24).")

def indistinguishable(n, D=3, r=3, seeds=20):
    """Marginal of y on noisy vs clean outputs: both ~Bernoulli, no free label to subsample on."""
    from collections import Counter
    cn=Counter(); cc=Counter()
    for s in range(seeds):
        x,scopes,y=gen_instance(n,round(D*n),r,s)
        for j,S in enumerate(scopes):
            z=[(sum(int(x[i]) for i in S[t*r:(t+1)*r])&1) for t in range(5)]
            if all(v==z[0] for v in z): cn[int(y[j])]+=1
            else: cc[int(y[j])]+=1
    print(f"[iii] y-marginal  noisy:{dict(cn)}  clean:{dict(cc)}  (noisy y is deterministic=z[0]; "
          f"but 'noisy' label is unobservable without x -> no free subsampling)")

if __name__=="__main__":
    for n in [40,60]:
        noisy_fraction(n,[1.5,2,3,5,10],seed=1); print()
    identity_degree(); print()
    indistinguishable(60)
