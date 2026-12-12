"""Exhaustive local checks of the first-column decoder over F4.
Standard library only. Does not recover the input columns from public outputs.
"""
from collections import Counter, defaultdict
from itertools import product
from random import Random
from importlib.machinery import SourceFileLoader
from pathlib import Path

F = range(4)
M = ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
I = (1,0,0,1)
N = (0,1,0,0)
O = (0,0,0,0)
def add(a,b): return tuple(x^y for x,y in zip(a,b))
def sm(t,a): return tuple(M[t][x] for x in a)
def mm(A,B):
    a,b,c,d=A; e,f,g,h=B
    return (M[a][e]^M[b][g],M[a][f]^M[b][h],M[c][e]^M[d][g],M[c][f]^M[d][h])
def det(A): a,b,c,d=A; return M[a][d]^M[b][c]
def inv(A): a,b,c,d=A; return (d,b,c,a)
def ad(A,B): return mm(mm(A,B),inv(A))
G = [a for a in product(F,repeat=4) if det(a)==1]
GI = {g:i for i,g in enumerate(G)}
T = [[GI[mm(g,h)] for h in G] for g in G]
assert len(G)==60
C = [(a,b) for a,b in product(F,repeat=2) if a or b]
B = [next(g for g in G if (g[0],g[2])==c) for c in C]
L = [[GI[mm(b,add(I,sm(t,N)))] for t in F] for b in B]
assert len({g for l in L for g in l})==60
param={g:(i,t) for i,l in enumerate(L) for t,g in enumerate(l)}
U=[ad(b,N) for b in B]

def coeff(i,j,k,R):
    """Choose any local solution and return it, plus its 3 coefficients."""
    t,u,v=min(R)
    a=G[L[i][t]]; b=G[L[j][u]]
    return (t,u,v),(U[i],ad(a,U[j]),ad(mm(a,b),U[k]))

def eval_lin(ts,ts0,cs):
    d=O
    for t,t0,c in zip(ts,ts0,cs):d=add(d,sm(t^t0,c))
    return d

def rank_solve(n,rows):
    """Exact elimination over F4, one solution with free variables zero."""
    piv={}
    for r in rows:
        r=list(r)
        for p,a in sorted(piv.items()):
            c=r[p]
            if c:r=[x^M[c][y] for x,y in zip(r,a)]
        p=next((i for i in range(n) if r[i]),None)
        if p is None:
            if r[-1]:return None,None
        else:
            c=next(x for x in (1,2,3) if M[x][r[p]]==1)
            piv[p]=[M[c][x] for x in r]
    x=[0]*n
    for p,r in sorted(piv.items(),reverse=True):
        x[p]=r[-1]
        for i in range(p+1,n):x[p]^=M[r[i]][x[i]]
    return x,n-len(piv)

def decode(H,Y,cols,relations):
    n=len(cols);rows=[]
    for (a,b,c),y in zip(H,Y):
        i,j,k=cols[a],cols[b],cols[c]
        R=relations.get((i,j,k,y))
        if not R:return None,None
        t0,cs=coeff(i,j,k,R)
        for q in range(4):
            row=[0]*(n+1)
            for v,t,d in zip((a,b,c),t0,cs):
                row[v]^=d[q];row[-1]^=M[t][d[q]]
            rows.append(row)
    t,d=rank_solve(n,rows)
    if t is None:return None,None
    return [L[i][x] for i,x in zip(cols,t)],d

def image(H,z):return [T[T[z[a]][z[b]]][z[c]] for a,b,c in H]

if __name__=='__main__':
    nil=[a for a in product(F,repeat=4) if mm(a,a)==O]
    assert len(nil)==16
    for a,b,c in product(nil,repeat=3):
        assert (mm(mm(add(I,a),add(I,b)),add(I,c))==I)==(add(add(a,b),c)==O)
    print('All 4096 nilpotent triples: product criterion equals zero sum.')
    relations=defaultdict(set)
    for a,b,c in product(range(60),repeat=3):
        i,x=param[a];j,y=param[b];k,z=param[c]
        relations[(i,j,k,T[T[a][b]][c])].add((x,y,z))
    counts=Counter()
    allts=list(product(F,repeat=3))
    for (i,j,k,Y),R in relations.items():
        t0,cs=coeff(i,j,k,R)
        assert {ts for ts in allts if eval_lin(ts,t0,cs)==O}==R
        counts[len(R)]+=1
    print('All 216000 group triples partitioned into',len(relations),'nonempty local relations:',sorted(counts.items()))
    print('All local relations agree exactly with affine F4 equations; empty relations:',15**3*60-len(relations))
    # Use the same simple regular host generator as the binary-list checker.
    helper=SourceFileLoader('binary_helper',str(Path(__file__).with_name('Kernel-R-increment-14-two-list-check.py'))).load_module()
    rng=Random(1415);counts=Counter()
    for n in (6,9,30,60,120):
        for repeat in range(12):
            H=helper.host(n,rng); W=[rng.randrange(60) for _ in range(n)]
            cols=[param[w][0] for w in W]; Y=image(H,W)
            z,d=decode(H,Y,cols,relations)
            assert z is not None and image(H,z)==Y and all(param[x][0]==i for x,i in zip(z,cols))
            counts[d]+=1
            if n==6:
                # Nonplanted words, including one-line perturbations, checked against brute force.
                for Y2 in (Y,[rng.randrange(60) for _ in Y],Y[:1]+[(Y[1]+1)%60]+Y[2:]):
                    z2,d2=decode(H,Y2,cols,relations)
                    has=any(image(H,z0)==Y2 for z0 in product(*(L[i] for i in cols)))
                    assert (z2 is not None)==has
                    if z2 is not None:assert image(H,z2)==Y2
    print('60 planted hosts: every supplied-column instance solved; nullities',dict(counts))
    print('36 six-variable instances checked against full list enumeration.')
