"""Attack 3: correlation / spectral attack targeting the 7/8 degree-2 correlation.
Generalises the r=2 pairwise-spectral attack to the quadratic form.

Signed quadratic matrix  M[a,b] = sum_j (-1)^{y_j} * 1[(a,b) a cross-block pair in scope j].
If a pair (a,b) carried signal, sign(top eigenvector) would correlate with planted sigma.
By 2-resilience every |S|<=2 Walsh coeff is 0 => expect ZERO pair signal at any m (recovery),
and the spectral-NORM distinguisher (refutation) only lifts off the random baseline at m ~ n^1.5.

We measure:
 (R) recovery overlap  |<sign(v_top), sigma>|/n  vs n, at m=Delta*n.
 (D) distinguishing: ||M||_2 for planted y vs random y, and the threshold m*(n).
Also a 'pair-correlation' direct estimate: best |E[(-1)^y sigma_a sigma_b]| over observed pairs.
"""
import numpy as np, random, math, sys
import scipy.sparse as sp
from scipy.sparse.linalg import eigsh
from lib import gen_instance, quad_terms

def build_M(n, scopes, y, r=3):
    I=[];J=[];Vv=[]
    for j,S in enumerate(scopes):
        sign=1.0 if y[j]==0 else -1.0
        blocks=[S[t*r:(t+1)*r] for t in range(5)]
        for s in range(5):
            for t in range(s+1,5):
                for a in blocks[s]:
                    for b in blocks[t]:
                        I.append(a);J.append(b);Vv.append(sign)
                        I.append(b);J.append(a);Vv.append(sign)
    return sp.coo_matrix((Vv,(I,J)),shape=(n,n)).tocsr()

def top_eig(M):
    # largest-magnitude eigenpair
    vals,vecs=eigsh(M,k=1,which='LM')
    return vals[0], vecs[:,0], vals

def spec_norm_sparse(M):
    vals=eigsh(M,k=2,which='BE',return_eigenvectors=False)
    return max(abs(vals.min()),abs(vals.max()))

def recovery(n, Delta, r=3, seed=0):
    x,scopes,y=gen_instance(n,round(Delta*n),r,seed)
    sigma=1.0-2.0*x  # (-1)^x
    M=build_M(n,scopes,y,r)
    lam,v,w=top_eig(M)
    sv=np.sign(v); sv[sv==0]=1
    ov=abs(np.dot(sv,sigma))/n
    # best pair-correlation directly measured on observed cross-block pairs
    return ov, lam

def spectral_norm(n, m, r=3, seed=0, planted=True):
    rng=random.Random(seed*7919+1)
    x,scopes,y=gen_instance(n,m,r,seed)
    if not planted:
        y=np.array([rng.randint(0,1) for _ in range(m)],dtype=np.uint8)
    M=build_M(n,scopes,y,r)
    return spec_norm_sparse(M)

if __name__=="__main__":
    print("[R] recovery overlap |<sign(v),sigma>|/n at m=Delta*n (3 seeds)")
    print(f"{'Delta':>6} {'n':>6} {'overlap(mean)':>14} {'lam_top':>10}")
    for Delta in [1.5,2,3,5,10]:
        for n in [200,500,1000,2000]:
            ovs=[recovery(n,Delta,3,s)[0] for s in range(3)]
            lam=recovery(n,Delta,3,0)[1]
            print(f"{Delta:>6} {n:>6} {np.mean(ovs):>14.4f} {lam:>10.1f}")
        print()

    print("\n[D] distinguishing: ||M|| planted vs random, at m = c * n^alpha")
    print("    ratio>1.1 means planted spectrally separable (refutation feasible).")
    print(f"{'alpha':>6} {'n':>6} {'m':>8} {'||M||plant':>11} {'||M||rand':>10} {'ratio':>7}")
    for alpha in [1.0,1.25,1.5]:
        for n in [200,500,1000,2000]:
            m=round(2*n**alpha)
            spn=np.mean([spectral_norm(n,m,3,s,True) for s in range(3)])
            srn=np.mean([spectral_norm(n,m,3,s,False) for s in range(3)])
            print(f"{alpha:>6} {n:>6} {m:>8} {spn:>11.1f} {srn:>10.1f} {spn/srn:>7.3f}")
        print()
