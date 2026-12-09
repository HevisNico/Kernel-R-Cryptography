"""AOW-style spectral refutation CERTIFICATE (group version), faithful Cauchy-Schwarz derivation.
Fix nontrivial irrep rho (d-dim). Pivot = position 3. For constraint j=(u,v,ell), b_j.
SAT (some x satisfies all)  ==>  F(x)=Sum_j tr(rho(b_j)^dag rho(x_u)rho(x_v)rho(x_ell)) = m*d.
Cauchy-Schwarz over ell then over (u,v)-pairs gives:  SAT ==> ||A||_op >= m*d / n,
 where A is the (P*d x P*d) Hermitian block matrix indexed by appearing (u,v) pairs:
   A[(u,v)][(u',v')] = Sum_{ell: (u,v,ell) and (u',v',ell) both constraints} rho(b_{uv ell}) rho(b_{u'v' ell})^dag.
 CERTIFICATE: if measured ||A|| < m*d/n  =>  UNSAT (sound: planted b always satisfies >=).
 Threshold in m = smallest m where random b is certified UNSAT. Run on LINEAR hosts."""
import sys, random, json, time
import os as _os
_HERE = _os.path.dirname(_os.path.abspath(__file__))
sys.path.insert(0, _os.path.join(_HERE, '..', 'gadget'))  # a5lib.py
sys.path.insert(0, _HERE)
import numpy as np, scipy.sparse as sp
from scipy.sparse.linalg import svds
import a5lib as L
from a5lib import G, MUL, INV, ONE, phi
import e4core_lin, rankattack as RA

RHO=RA.RHO4.astype(complex); d=4

def build_A(n,W,b):
    bypiv={}
    for j,(u,v,w) in enumerate(W): bypiv.setdefault(w,[]).append((u,v,j))
    # appearing (u,v) pairs -> index
    pidx={}
    for (u,v,w) in W:
        if (u,v) not in pidx: pidx[(u,v)]=len(pidx)
    P=len(pidx)
    blocks={}  # (pi,pj)-> dxd accumulation
    for ell,lst in bypiv.items():
        for a in range(len(lst)):
            u,v,j=lst[a]
            for bb in range(len(lst)):
                up,vp,jp=lst[bb]
                pi=pidx[(u,v)]; pj=pidx[(up,vp)]
                blk=RHO[b[j]]@RHO[b[jp]].conj().T
                key=(pi,pj); blocks[key]=blocks.get(key,0)+blk
    if not blocks: return 0.0,P
    # assemble sparse P*d x P*d
    rows=[];cols=[];vals=[]
    for (pi,pj),blk in blocks.items():
        for a in range(d):
            for c in range(d):
                if blk[a,c]!=0:
                    rows.append(pi*d+a); cols.append(pj*d+c); vals.append(blk[a,c])
    Am=sp.csr_matrix((vals,(rows,cols)),shape=(P*d,P*d))
    # Hermitian by construction (A[(uv)(u'v')] = conj-transpose of A[(u'v')(uv)]); use svds for ||A||
    if P*d<3:
        return float(np.linalg.norm(Am.toarray(),2)),P
    s=svds(Am,k=1,return_singular_vectors=False)
    return float(s[0]),P

def gen_linear_m(n,m,rng):
    cap=n*(n-1)//6; m=min(m,cap-1); W=[]
    while len(W)<m: W.append(tuple(rng.sample(range(n),3)))
    return e4core_lin.make_linear(W,rng)

if __name__=='__main__':
    n=int(sys.argv[1]); cs=[float(x) for x in sys.argv[2].split(',')]; NT=int(sys.argv[3]) if len(sys.argv)>3 else 3
    nonlin='--nonlinear' in sys.argv
    rng=random.Random(777)
    out=open('logs/spectral_cert%s.jsonl'%('_nl' if nonlin else ''),'a')
    print(f"=== AOW norm certificate, {'NON-LINEAR' if nonlin else 'LINEAR'} hosts, n={n}, d={d} ===")
    print(f"    SAT => ||A|| >= m*d/n ; refute random b when ||A|| < threshold=m*d/n")
    for c in cs:
        m0=int(c*n**1.5)
        thr_l=[]; norm_p=[]; norm_r=[]; refr=0; falsep=0; mm=0
        for t in range(NT):
            W=gen_linear_m(n,m0,rng) if not nonlin else [tuple(rng.sample(range(n),3)) for _ in range(m0)]
            mm=len(W); thr=mm*d/n; thr_l.append(thr)
            x=[rng.randrange(G) for _ in range(n)]
            bp=phi(W,x); br=[rng.randrange(G) for _ in W]
            Ap,P=build_A(n,W,bp); Ar,_=build_A(n,W,br)
            norm_p.append(Ap); norm_r.append(Ar)
            if Ar<thr: refr+=1
            if Ap<thr: falsep+=1
            out.write(json.dumps(dict(n=n,c=c,m=mm,P=P,thr=thr,normA_planted=Ap,normA_random=Ar,
                                      refuted_random=bool(Ar<thr),false_refute_planted=bool(Ap<thr)))+'\n')
        out.flush()
        print(f"  c={c:4.1f} m={mm:6d} thr={np.mean(thr_l):8.1f} | ||A|| planted {np.mean(norm_p):8.1f} "
              f"random {np.mean(norm_r):8.1f} | random refuted {refr}/{NT} | planted FALSE-refute {falsep}/{NT}",flush=True)

def regime_theta():
    import a5lib as L2
    from a5lib import regular
    rng=random.Random(2024)
    print("=== certificate at m=Theta(n): LINEAR d=4 & d=5 regular hosts (the real regime) ===")
    for d_ in (4,5):
        for n in (60,120,240,360):
            W=regular(n,d_,rng); W=e4core_lin.make_linear(W,rng); mm=len(W); thr=mm*d/n
            x=[rng.randrange(G) for _ in range(n)]
            bp=phi(W,x); br=[rng.randrange(G) for _ in W]
            Ap,P=build_A(n,W,bp); Ar,_=build_A(n,W,br)
            print(f"  d={d_} n={n:4d} m={mm:4d} thr={thr:6.1f} | ||A|| planted {Ap:6.1f} random {Ar:6.1f} | "
                  f"refuted {int(Ar<thr)} false {int(Ap<thr)}",flush=True)
