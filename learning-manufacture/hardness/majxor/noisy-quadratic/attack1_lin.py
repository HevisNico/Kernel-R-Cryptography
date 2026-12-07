"""Attack 1: noisy linearisation of the degree-2 (and exact degree-4) system.
Key questions:
 (a) how many distinct x-monomials (deg<=2) appear vs m -> #unknowns for linearisation
 (b) rank of the deg-2 linear system vs m: when is x pinned down (needs #eqs >= #unknowns)
 (c) noise: the deg-2 equations are wrong on 1/16 of outputs -> Gaussian elim is inconsistent;
     show the noiseless-subsystem threshold, and that at linear m it is hopeless.
 (d) exact Arora-Ge: ANF degree is 4 -> deg-4 linearisation needs ~ sum C(n,i) unknowns.
"""
import numpy as np, itertools, math, sys
from lib import gen_instance, quad_terms, eval_quad, gf2_rank_fast

def monomial_index(n):
    # map linear var i -> i ; pair (a,b) -> n + index in C(n,2)
    # we build lazily
    return {}

def deg2_counts(n, Deltas, r=3, seed=0):
    print(f"\n[A] distinct deg-2 x-monomials vs m   (n={n}, N2=C(n,2)={n*(n-1)//2})")
    print(f"{'Delta':>6} {'m':>7} {'#quad-mon':>10} {'#unknowns':>10} {'m>=unk?':>8}")
    for D in Deltas:
        m=round(D*n)
        x,scopes,y=gen_instance(n,m,r,seed)
        quad=set();
        for S in scopes:
            _,pairs=quad_terms(S,r)
            quad.update(pairs)
        unk=n+len(quad)   # linear n + distinct quads (constant folded)
        print(f"{D:>6} {m:>7} {len(quad):>10} {unk:>10} {str(m>=unk):>8}")

def deg2_rank(n, Deltas, r=3, seed=0):
    """Build the deg-2 linear system over GF2 (ignoring noise, using the quad-approx
    equations) and report rank vs #unknowns. If rank<#unknowns, x not pinned by linearisation."""
    print(f"\n[B] deg-2 linear-system rank (noiseless-model) vs m  (n={n})")
    print(f"{'Delta':>6} {'m':>7} {'#unk':>7} {'rank':>7} {'pinned?':>8} {'#noisy':>7}")
    for D in Deltas:
        m=round(D*n)
        x,scopes,y=gen_instance(n,m,r,seed)
        # global monomial ids
        colid={}
        def cid(key):
            if key not in colid: colid[key]=len(colid)
            return colid[key]
        rows=[]; noisy=0
        rhs=[]
        for j,S in enumerate(scopes):
            lin,pairs=quad_terms(S,r)
            bits=0
            for i in lin: bits |= (1<<cid(('L',i)))
            for p in pairs: bits |= (1<<cid(('Q',p)))
            # rhs = y_j XOR 1 (since Q=1+e1+e2 => e1+e2 = y+1)
            r_j=(int(y[j])^1)&1
            rows.append(bits | (r_j<<62)|0)  # we keep rhs separately
            rhs.append(r_j)
            if eval_quad(x,S,r)!=y[j]: noisy+=1
        nunk=len(colid)
        # rank of coefficient matrix (without rhs)
        coeff=[]
        for j,S in enumerate(scopes):
            lin,pairs=quad_terms(S,r)
            bits=0
            for i in lin: bits |= (1<<colid[('L',i)])
            for p in pairs: bits |= (1<<colid[('Q',p)])
            coeff.append(bits)
        rk=gf2_rank_fast(coeff)
        pinned = (rk==nunk)   # necessary (not sufficient w/ noise) for unique x
        print(f"{D:>6} {m:>7} {nunk:>7} {rk:>7} {str(pinned):>8} {noisy:>7}")

def deg4_count(ns):
    print(f"\n[D] exact Arora-Ge: deg-4 linearisation unknowns ~ sum_{{i<=4}} C(n,i)")
    print(f"{'n':>6} {'deg2 ~n^2/2':>12} {'deg4 unknowns':>16} {'deg4/n':>10}")
    for n in ns:
        d2=1+n+math.comb(n,2)
        d4=sum(math.comb(n,i) for i in range(5))
        print(f"{n:>6} {math.comb(n,2):>12} {d4:>16} {d4/n:>10.1f}")

if __name__=="__main__":
    Deltas=[1.5,2,3,5,10]
    for n in [40,60]:
        deg2_counts(n,Deltas+[n/2,n/1.8],seed=1)  # include ~ n/2 stretch to see saturation
    for n in [30,40,60]:
        deg2_rank(n,Deltas,seed=1)
    # big-Delta rank sweep: where does linearisation pin x?
    print("\n[B2] rank sweep to find linearisation threshold m*(n) (pinned=True)")
    for n in [20,30,40]:
        N2=n*(n-1)//2+n
        print(f" n={n}, deg-2 #unknowns upper bound ~ {N2}")
        for D in [n/4,n/3,n/2.5,n/2,n/1.7,n/1.5]:
            m=round(D*n)
            x,scopes,y=gen_instance(n,m,3,1)
            colid={}
            def cid(k):
                if k not in colid: colid[k]=len(colid)
                return colid[k]
            coeff=[]
            for S in scopes:
                lin,pairs=quad_terms(S,3); bits=0
                for i in lin: bits|=1<<cid(('L',i))
                for p in pairs: bits|=1<<cid(('Q',p))
                coeff.append(bits)
            rk=gf2_rank_fast(coeff)
            print(f"   m={m:>5} (m/n={m/n:5.2f}, m/n^2={m/n**2:.3f}) #unk={len(colid):>5} rank={rk:>5} pinned={rk==len(colid)}")
    deg4_count([20,40,80,160,320])
