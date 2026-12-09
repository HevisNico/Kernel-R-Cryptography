"""CHVW rank attack on our A5 3-block-local instances.
Faithful matrix rep: 5x5 permutation matrices (or 4-dim standard), exact rank over prime field p.
Pattern (reconstruction of CHVW 'Pattern (13)'): a 2x2 rectangle = shared MIDDLE variable s, two first-position
vars {u1,u2}, two third-position vars {w1,w2}, all four constraints (u_i, s, w_k) present.
Then for planted b:  rho(b_ik) = rho(x_{u_i}) rho(x_s) rho(x_{w_k}); the 2w x 2w block matrix
    M = [[rho(b_11), rho(b_12)], [rho(b_21), rho(b_22)]] = Ucol . rho(x_s) . Vrow  has rank <= w.
For random b the blocks are independent -> rank = 2w whp. Equivalent exact consequence (refutation witness):
    b_11 b_21^{-1} b_22 b_12^{-1} = e.
Rectangles require two edges sharing 2 vertices -> IMPOSSIBLE on a linear host.
"""
import sys, random, json, time, itertools
import os as _os
_HERE = _os.path.dirname(_os.path.abspath(__file__))
sys.path.insert(0, _os.path.join(_HERE, '..', 'gadget'))  # a5lib.py
sys.path.insert(0, _HERE)
import a5lib as L
import numpy as np
from a5lib import G, MUL, INV, ONE, phi, regular

P = int(sys.argv[sys.argv.index('--p')+1]) if '--p' in sys.argv else 10007  # prime field

# ---- representations of A5 as integer matrices ----
def perm_rep():
    R = np.zeros((G,5,5),dtype=np.int64)
    for a,p in enumerate(L.PERMS):
        for j in range(5): R[a][p[j]][j] = 1
    return R, 5
RHO5,_ = perm_rep()

def std_rep():
    # 4-dim standard = perm rep restricted to sum-zero subspace. Build integer basis B (5x4), columns e_i - e_4.
    B = np.zeros((5,4),dtype=np.int64)
    for i in range(4): B[i][i]=1; B[4][i]=-1
    # rho4(g) solves B @ rho4 = RHO5[g] @ B  (RHO5 preserves sum-zero so a solution exists over Q, here integer)
    R4=np.zeros((G,4,4),dtype=np.int64)
    # least squares over integers: since columns of B are independent, use pseudo-inverse over Q then round
    Bp=np.linalg.pinv(B.astype(float))
    for g in range(G):
        M=Bp@(RHO5[g].astype(float)@B.astype(float)); R4[g]=np.rint(M).astype(np.int64)
    return R4,4
RHO4,_=std_rep()

def rank_modp(Mint,p=P):
    A=(Mint.astype(np.int64)%p).astype(np.int64); r=0; rows,cols=A.shape
    pr=0
    for c in range(cols):
        piv=-1
        for i in range(pr,rows):
            if A[i,c]%p!=0: piv=i;break
        if piv<0: continue
        A[[pr,piv]]=A[[piv,pr]]
        inv=pow(int(A[pr,c]),p-2,p)
        A[pr]=(A[pr]*inv)%p
        for i in range(rows):
            if i!=pr and A[i,c]%p!=0:
                A[i]=(A[i]-A[i,c]*A[pr])%p
        pr+=1
        if pr==rows: break
    return pr

def find_rectangles(W, limit=None):
    """rectangles with shared MIDDLE variable. returns list of (u1,u2,w1,w2, j11,j12,j21,j22)."""
    bymid={}
    for j,(u,v,w) in enumerate(W):
        bymid.setdefault(v,[]).append((u,w,j))
    rects=[]
    for v,lst in bymid.items():
        if len(lst)<4:
            # still could form K22 only with >=4 edges; but need >=2 distinct u and w and 4 edges
            if len(lst)<4: continue
        edge={}
        for (u,w,j) in lst: edge[(u,w)]=j
        us=sorted({u for (u,w,j) in lst}); ws=sorted({w for (u,w,j) in lst})
        for u1,u2 in itertools.combinations(us,2):
            for w1,w2 in itertools.combinations(ws,2):
                if (u1,w1) in edge and (u1,w2) in edge and (u2,w1) in edge and (u2,w2) in edge:
                    rects.append((u1,u2,w1,w2,edge[(u1,w1)],edge[(u1,w2)],edge[(u2,w1)],edge[(u2,w2)]))
                    if limit and len(rects)>=limit: return rects
    return rects

def block_matrix(RHO,w,b,j11,j12,j21,j22):
    top=np.hstack([RHO[b[j11]],RHO[b[j12]]])
    bot=np.hstack([RHO[b[j21]],RHO[b[j22]]])
    return np.vstack([top,bot])

def cycle_eq(b,j11,j12,j21,j22):
    # b_11 b_21^{-1} b_22 b_12^{-1} == e ?
    e=MUL[MUL[MUL[b[j11],INV[b[j21]]],b[j22]],INV[b[j12]]]
    return int(e)==ONE

def run_rank_attack(n,W,b,RHO,w,maxrects=200):
    rects=find_rectangles(W,limit=maxrects)
    nrect=len(rects)
    deficient=0; full=0; refuted=False; checked=0; ranks=[]
    for rec in rects:
        j=rec[4:]
        M=block_matrix(RHO,w,b,*j)
        r=rank_modp(M); ranks.append(r)
        checked+=1
        if r<=w: deficient+=1      # structured signature (planted): rank <= w
        else: full+=1              # rank > w : looks random on this rectangle
        if not cycle_eq(b,*j): refuted=True   # exact UNSAT witness (group 4-cycle)
    return dict(nrect=nrect,checked=checked,deficient=deficient,full=full,refuted=refuted,
                maxrank=max(ranks) if ranks else None)

def gen_host(n,rng,regime,linear=False):
    if regime=='reg4': W=regular(n,4,rng)
    elif regime=='reg5': W=regular(n,5,rng)
    else:  # c*n^1.5 random ordered triples
        c=float(regime[1:]); m=int(c*n**1.5); W=[]
        while len(W)<m:
            e=tuple(rng.sample(range(n),3)); W.append(e)
    if linear:
        from importlib import import_module
        import e4core_lin
        W=e4core_lin.make_linear(W,rng)
    return W

if __name__=='__main__':
    repname=sys.argv[sys.argv.index('--rep')+1] if '--rep' in sys.argv else 'std4'
    RHO,w=(RHO4,4) if repname=='std4' else (RHO5,5)
    sizes=[int(x) for x in sys.argv[1].split(',')]
    regimes=sys.argv[2].split(',')
    NT=int(sys.argv[3]) if len(sys.argv)>3 and not sys.argv[3].startswith('--') else 3
    linear='--linear' in sys.argv
    rng=random.Random(918)
    out=open('logs/rankattack_%s%s.jsonl'%(repname,'_lin' if linear else ''),'a')
    for n in sizes:
        for regime in regimes:
            agg=[]
            for t in range(NT):
                W=gen_host(n,rng,regime,linear=linear)
                x=[rng.randrange(G) for _ in range(n)]
                bp=phi(W,x); br=[rng.randrange(G) for _ in W]
                t0=time.time()
                rp=run_rank_attack(n,W,bp,RHO,w); rr=run_rank_attack(n,W,br,RHO,w)
                rec=dict(n=n,regime=regime,m=len(W),linear=linear,rep=repname,trial=t,
                         planted=rp,random=rr,secs=round(time.time()-t0,2))
                out.write(json.dumps(rec)+'\n'); out.flush(); agg.append(rec)
            nr=np.mean([a['planted']['nrect'] for a in agg])
            pl_def=sum(1 for a in agg if a['planted']['nrect']>0 and a['planted']['deficient']==a['planted']['nrect'])
            succ=sum(1 for a in agg if a['planted']['nrect']>0 and a['planted']['deficient']==a['planted']['nrect']
                     and a['random']['refuted'])
            print(f"n={n:5d} {regime:7s} m={agg[0]['m']:7d} lin={linear} rep={repname} "
                  f"rects(planted)~{nr:7.1f} | planted all rank<=w {pl_def}/{NT} "
                  f"| random refuted {sum(a['random']['refuted'] for a in agg)}/{NT} | distinguisher {succ}/{NT}",flush=True)
