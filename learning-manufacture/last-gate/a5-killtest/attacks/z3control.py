"""Z3 abelian twin control: x_u + x_v + x_w = b_j over GF(3). Gaussian elimination over GF(3).
Expectation: GE refutes random b at m=Theta(n) (as soon as m>n it is inconsistent whp); solves planted b.
This validates that linear algebra over the GROUP kills the abelian twin at Theta(n) -- the thing that
FAILS for A5 (perfect, non-abelian)."""
import sys, random, json, time
import os as _os
_HERE = _os.path.dirname(_os.path.abspath(__file__))
sys.path.insert(0, _os.path.join(_HERE, '..', 'gadget'))  # a5lib.py
sys.path.insert(0, _HERE)
from a5lib import regular
import e4core_lin

def gf3_consistent(n,W,b):
    """returns (consistent, rank) of the linear system over GF(3). rows = constraints, cols = n vars + rhs."""
    p=3
    rows=[]
    for j,(u,v,w) in enumerate(W):
        r=[0]*(n+1)
        for t in (u,v,w): r[t]=(r[t]+1)%p
        r[n]=b[j]%p
        rows.append(r)
    # Gaussian elimination
    pr=0; m=len(rows); pivcol=[]
    for c in range(n):
        piv=-1
        for i in range(pr,m):
            if rows[i][c]%p!=0: piv=i;break
        if piv<0: continue
        rows[pr],rows[piv]=rows[piv],rows[pr]
        inv=pow(rows[pr][c],p-2,p)
        rows[pr]=[(x*inv)%p for x in rows[pr]]
        for i in range(m):
            if i!=pr and rows[i][c]%p!=0:
                f=rows[i][c]
                rows[i]=[(rows[i][k]-f*rows[pr][k])%p for k in range(n+1)]
        pr+=1; pivcol.append(c)
        if pr==m: break
    # inconsistent if some row is all-zero in vars but nonzero rhs
    for i in range(m):
        if all(rows[i][c]%p==0 for c in range(n)) and rows[i][n]%p!=0:
            return False, pr
    return True, pr

def gen_linear(n,d,rng):
    W=regular(n,d,rng); return e4core_lin.make_linear(W,rng)

def gen_dense_linear(n,c,rng):
    m=int(c*n**1.5); W=[]
    cap=n*(n-1)//6  # max edges for a linear 3-uniform host
    m=min(m,cap-1)
    while len(W)<m:
        W.append(tuple(rng.sample(range(n),3)))
    return e4core_lin.make_linear(W,rng)

if __name__=='__main__':
    rng=random.Random(303)
    sizes=[int(x) for x in sys.argv[1].split(',')]
    NT=int(sys.argv[2]) if len(sys.argv)>2 else 5
    out=open('logs/z3control.jsonl','a')
    print("Z3 control (GF(3) Gaussian elimination), linear d=4 hosts, m=Theta(n):")
    for n in sizes:
        rp=rr=0
        for t in range(NT):
            W=gen_linear(n,4,rng)
            x=[rng.randrange(3) for _ in range(n)]
            bp=[ (x[u]+x[v]+x[w])%3 for (u,v,w) in W]
            br=[rng.randrange(3) for _ in W]
            cp,rkp=gf3_consistent(n,W,bp); cr,rkr=gf3_consistent(n,W,br)
            rp+=int(cp); rr+=int(not cr)
            out.write(json.dumps(dict(n=n,m=len(W),trial=t,planted_consistent=cp,random_inconsistent=not cr,rank=rkp))+'\n')
        print(f"  n={n:4d} m={len(W):4d}  planted SAT(consistent) {rp}/{NT} | random refuted(inconsistent) {rr}/{NT}",flush=True)
    out.flush()
