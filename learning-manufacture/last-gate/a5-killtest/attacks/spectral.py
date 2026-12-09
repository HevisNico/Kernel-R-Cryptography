"""AOW-style spectral (Kikuchi level-1) refutation, group version, faithful to AOW App A.2 eq (32).
Pivot = position 3 (variable w). Two constraints sharing the pivot variable ell=(.,.,ell): their transfer
 rho(b_j) rho(b_j')^{-1} cancels x_ell and, for planted b, factors as g(u,v) g(u',v')^{-1}
 with g(a,b)=rho(x_a)rho(x_b). So the AOW matrix
   B[(u_j,u_j')][(v_j,v_j')] = sum over pivot-sharing (j,j')  chi( b_j b_j'^{-1} ),  chi = character of a
 nontrivial irrep (tr rho / d). Planted: all terms in a cell are the SAME constant chi(g g'^{-1}) -> add
 COHERENTLY -> large sigma_max once a cell is hit by >=2 pivots (birthday at m ~ n^{3/2}). Random b: terms
 are independent ~0-mean -> incoherent -> small sigma_max. Threshold in m = where planted/random separates.
Run on LINEAR hosts (two edges share <=1 vertex; sharing the pivot variable is allowed)."""
import sys, random, json, time
import os as _os
_HERE = _os.path.dirname(_os.path.abspath(__file__))
sys.path.insert(0, _os.path.join(_HERE, '..', 'gadget'))  # a5lib.py
sys.path.insert(0, _HERE)
import numpy as np, scipy.sparse as sp
from scipy.sparse.linalg import svds
import a5lib as L
from a5lib import G, MUL, INV, ONE, phi, regular
import e4core_lin, rankattack as RA

CHI5=np.array([np.trace(RA.RHO5[g]) for g in range(G)],dtype=float)          # perm char (dim5)
CHI4=np.array([np.trace(RA.RHO4[g]) for g in range(G)],dtype=float)/4.0       # std irrep char normalised
# Z3 character
import cmath
W3=np.array([cmath.exp(2j*cmath.pi*s/3) for s in range(3)])

def build_B_a5(n,W,b,chi):
    bypiv={}
    for j,(u,v,w) in enumerate(W): bypiv.setdefault(w,[]).append((u,v,j))
    rows={}; cols={}; data={}
    for ell,lst in bypiv.items():
        for ai in range(len(lst)):
            u,v,j=lst[ai]
            for bi in range(len(lst)):
                if bi==ai: continue
                up,vp,jp=lst[bi]
                r=(u,up); c=(v,vp)
                ri=rows.setdefault(r,len(rows)); ci=cols.setdefault(c,len(cols))
                h=MUL[b[j],INV[b[jp]]]
                data[(ri,ci)]=data.get((ri,ci),0.0)+chi[h]
    if not data: return 0.0,0
    R=len(rows); C=len(cols)
    ii=np.array([k[0] for k in data]); jj=np.array([k[1] for k in data]); vv=np.array(list(data.values()))
    Bm=sp.csr_matrix((vv,(ii,jj)),shape=(R,C))
    k=min(1,min(R,C)-1) if min(R,C)>1 else 0
    if min(R,C)<2: return float(abs(vv).max()),min(R,C)
    s=svds(Bm,k=1,return_singular_vectors=False)
    return float(s[0]),min(R,C)

def build_B_z3(n,W,b):
    bypiv={}
    for j,(u,v,w) in enumerate(W): bypiv.setdefault(w,[]).append((u,v,j))
    rows={}; cols={}; data={}
    for ell,lst in bypiv.items():
        for ai in range(len(lst)):
            u,v,j=lst[ai]
            for bi in range(len(lst)):
                if bi==ai: continue
                up,vp,jp=lst[bi]
                r=(u,up); c=(v,vp)
                ri=rows.setdefault(r,len(rows)); ci=cols.setdefault(c,len(cols))
                data[(ri,ci)]=data.get((ri,ci),0+0j)+W3[(b[j]-b[jp])%3]
    if not data: return 0.0,0
    R=len(rows);C=len(cols)
    ii=np.array([k[0] for k in data]);jj=np.array([k[1] for k in data]);vv=np.array(list(data.values()))
    Bm=sp.csr_matrix((vv,(ii,jj)),shape=(R,C))
    if min(R,C)<2: return float(abs(vv).max()),min(R,C)
    s=svds(Bm,k=1,return_singular_vectors=False); return float(s[0]),min(R,C)

def gen_linear_m(n,m,rng):
    cap=n*(n-1)//6
    m=min(m,cap-1); W=[]
    while len(W)<m: W.append(tuple(rng.sample(range(n),3)))
    return e4core_lin.make_linear(W,rng)

if __name__=='__main__':
    mode=sys.argv[1]  # 'a5' or 'z3'
    n=int(sys.argv[2]); cs=[float(x) for x in sys.argv[3].split(',')]; NT=int(sys.argv[4]) if len(sys.argv)>4 else 3
    rng=random.Random(515)
    out=open('logs/spectral_%s.jsonl'%mode,'a')
    print(f"=== spectral {mode}, LINEAR hosts, n={n}  (sigma_max planted vs random, scan m) ===")
    for c in cs:
        m=int(c*n**1.5); pr=[]; rr=[]; dim=0
        for t in range(NT):
            W=gen_linear_m(n,m,rng); mm=len(W)
            x=[rng.randrange(G if mode=='a5' else 3) for _ in range(n)]
            if mode=='a5':
                bp=phi(W,x); br=[rng.randrange(G) for _ in W]
                sp_p,dim=build_B_a5(n,W,bp,CHI4); sp_r,_=build_B_a5(n,W,br,CHI4)
            else:
                bp=[(x[u]+x[v]+x[w])%3 for (u,v,w) in W]; br=[rng.randrange(3) for _ in W]
                sp_p,dim=build_B_z3(n,W,bp); sp_r,_=build_B_z3(n,W,br)
            pr.append(sp_p); rr.append(sp_r)
            out.write(json.dumps(dict(mode=mode,n=n,m=mm,c=c,trial=t,sigma_planted=sp_p,sigma_random=sp_r,dim=dim))+'\n')
        out.flush()
        ratio=np.mean(pr)/max(np.mean(rr),1e-9)
        print(f"  c={c:4.1f} m={m:6d} Bdim~{dim:6d} | sigma planted {np.mean(pr):8.2f} random {np.mean(rr):8.2f} | ratio {ratio:5.2f}",flush=True)
