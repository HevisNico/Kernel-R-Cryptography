# Linear consequences of R_b = {(x,y,z): xyz=b} over A5.
# (1) one-hot enc.: solutions (a,b,c,d) of a_x+b_y+c_z+d=0 on R_b, over GF(p), p=2,3,5.
#     Expected: only the 3 "one-hot sum" directions (a=const, etc. with d fixing), i.e. dim 3.
# (2) 6-bit binary enc.: affine hull dimension of R_b in GF(2)^18.
import itertools, sys
def compose(p,q): return tuple(p[q[i]] for i in range(5))
def inv(p):
    r=[0]*5
    for i,v in enumerate(p): r[v]=i
    return tuple(r)
def parity(p):
    s=0; p=list(p)
    for i in range(5):
        for j in range(i+1,5):
            if p[i]>p[j]: s^=1
    return s
G=[p for p in itertools.permutations(range(5)) if parity(p)==0]
assert len(G)==60
idx={g:i for i,g in enumerate(G)}
def rank_mod(rows, p):
    rows=[r[:] for r in rows]; rk=0; ncol=len(rows[0]) if rows else 0
    for c in range(ncol):
        piv=None
        for i in range(rk,len(rows)):
            if rows[i][c]%p: piv=i;break
        if piv is None: continue
        rows[rk],rows[piv]=rows[piv],rows[rk]
        iv=pow(rows[rk][c],p-2,p)
        rows[rk]=[(v*iv)%p for v in rows[rk]]
        for i in range(len(rows)):
            if i!=rk and rows[i][c]%p:
                f=rows[i][c]; rows[i]=[(a-f*b)%p for a,b in zip(rows[i],rows[rk])]
        rk+=1
    return rk
res={}
for bi in [0,7,33]:
    b=G[bi]
    R=[(x,y,compose(inv(compose(x,y)),b)) for x in G for y in G]
    # (1) unknowns: a_0..59, b_0..59, c_0..59, d  -> 181 columns; one equation per point
    for p in [2,3,5]:
        rows=[]
        for (x,y,z) in R:
            r=[0]*181; r[idx[x]]=1; r[60+idx[y]]=1; r[120+idx[z]]=1; r[180]=1; rows.append(r)
        rk=rank_mod(rows,p); res[(bi,'onehot',p)]=181-rk
    # (2) binary encoding: points in GF(2)^18 ; affine hull dim = rank of differences
    enc=lambda g:[(idx[g]>>t)&1 for t in range(6)]
    pts=[enc(x)+enc(y)+enc(z) for (x,y,z) in R]
    diffs=[[a^b for a,b in zip(pt,pts[0])] for pt in pts[1:]]
    res[(bi,'bits_affdim')]=rank_mod(diffs,2)
for k,v in sorted(res.items(),key=str): print(k,v)
