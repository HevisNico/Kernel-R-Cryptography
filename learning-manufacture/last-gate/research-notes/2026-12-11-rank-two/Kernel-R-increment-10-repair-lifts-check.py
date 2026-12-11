"""Finite checks of the three Sylow lifts and a commuting one-line repair.
Standard library only.  Permutations act by composition, rightmost first.
These checks do not prove the random-host entropy theorem or P=NP.
"""
from itertools import permutations, product, combinations
from random import Random
from math import prod

I = tuple(range(5))
def even(p): return sum(p[i]>p[j] for i in range(5) for j in range(i+1,5))%2==0
def compose(a,b): return tuple(a[b[i]] for i in range(5))
G = [p for p in permutations(range(5)) if even(p)]
idx = {g:i for i,g in enumerate(G)}
e = idx[I]
M = [[idx[compose(a,b)] for b in G] for a in G]
inv = [next(b for b in range(60) if M[a][b]==e) for a in range(60)]
Ad = [[M[M[g][h]][inv[g]] for h in range(60)] for g in range(60)]
order=[]
for a in range(60):
    z=a; k=1
    while z!=e: z=M[z][a]; k+=1
    order.append(k)
P=(2,3,5)
blocks={p:sorted({tuple(b for b in range(60) if M[a][b]==M[b][a]) for a in range(60) if order[a]==p}) for p in P}
assert [len(blocks[p]) for p in P]==[5,10,6]
# In A5 every nonidentity centralizer is exactly the corresponding Sylow subgroup.
enc={}; basis={}; decode={}; dim={}; rep={}; slices={}
for p in P:
    basis[p]=[]; slices[p]=[]
    for subgroup in blocks[p]:
        non=[x for x in subgroup if x!=e]
        start=len(basis[p]); basis[p].extend(non[:2] if p==2 else non[:1]); slices[p].append(range(start,len(basis[p])))
    dim[p]=len(basis[p]); d=dim[p]
    enc[p]=[(0,)*d for _ in G]
    for subgroup,sl in zip(blocks[p],slices[p]):
        for coeffs in product(range(p),repeat=len(sl)):
            h=e; vec=[0]*d
            for i,k in zip(sl,coeffs):
                vec[i]=k
                for _ in range(k): h=M[h][basis[p][i]]
            enc[p][h]=tuple(vec)
    decode[p]={enc[p][a]:a for a in range(60) if order[a] in (1,p)}
    assert len(decode[p])==1+sum(order[a]==p for a in range(60))
    rep[p]=[[enc[p][Ad[g][a]] for a in basis[p]] for g in range(60)]
assert [dim[p] for p in P]==[10,10,6]

def matvec(columns,x,p):
    return tuple(sum(c[j]*v for c,v in zip(columns,x))%p for j in range(len(x)))
for g,h in product(range(60),repeat=2):
    for p in P:
        assert matvec(rep[p][g],enc[p][h],p)==enc[p][Ad[g][h]]
        # Equivariance on the group elements checks each basis element too.

# All 60^3 ordered triples: linear equations in all lifts iff commuting and product 1.
# Conjugation equivariance makes this check valid for every transported triple.
allenc=[tuple(x for p in P for x in enc[p][a]) for a in range(60)]
mods=tuple(p for p in P for _ in range(dim[p]))
count=0
for a,b,c in product(range(60),repeat=3):
    ok=all((x+y+z)%p==0 for x,y,z,p in zip(allenc[a],allenc[b],allenc[c],mods))
    expected=M[M[a][b]][c]==e and M[a][b]==M[b][a]
    assert ok==expected
    count+=ok
assert count==300
print('A5: 216000 ordered triples checked, 300 commuting product-one triples; 10800 equivariance checks.')

def nullspace(A,p,N):
    A=[list(row) for row in A]; piv=[]; r=0
    for c in range(N):
        k=next((k for k in range(r,len(A)) if A[k][c]%p),None)
        if k is None: continue
        A[r],A[k]=A[k],A[r]
        s=pow(A[r][c]%p,-1,p); A[r]=[(s*x)%p for x in A[r]]
        for k in range(len(A)):
            if k!=r and A[k][c]%p:
                s=A[k][c]; A[k]=[(x-s*y)%p for x,y in zip(A[k],A[r])]
        piv.append(c);r+=1
    free=[j for j in range(N) if j not in piv]; B=[]
    for j in free:
        v=[0]*N;v[j]=1
        for i,k in enumerate(piv):v[k]=(-A[i][j])%p
        B.append(tuple(v))
    return B

def incidence(H,n):return [[int(i in row) for i in range(n)] for row in H]
def affine_rank(A,p,N):return N-len(nullspace(A,p,N))
# Fixed simple 4-regular host, found by a seeded search in the configuration model.
n=9; m=12; j=11
H=[(4,5,6),(1,2,6),(1,2,8),(0,1,4),(0,3,5),(2,3,7),
   (0,2,4),(5,7,8),(4,5,8),(3,6,8),(1,3,7),(0,6,7)]
assert len(set(map(frozenset,H)))==m
assert all(sum(v in row for row in H)==4 for v in range(n))
A=incidence(H,n);Ap=A[:j]+A[j+1:]
assert affine_rank(A,5,n)==n
assert [affine_rank(Ap,p,n) for p in P]==[n,n-1,n-1]
print('Host:',H,'erased row:',j)

def lift_rows(H,W,p,exceptions):
    n=len(W); d=dim[p]; rows=[]
    for j,(a,b,c) in enumerate(H):
        if j in exceptions:continue
        transports=(e,W[a],M[W[a]][W[b]])
        for out in range(d):
            row=[0]*(n*d)
            for v,g in zip((a,b,c),transports):
                for k in range(d):row[v*d+k]=rep[p][g][k][out]
            rows.append(row)
    return rows

def enumerate_kernel(B,p,N):
    # Iterative accumulation avoids recomputing the full basis sum for every vector.
    cur=[0]*N
    def go(i):
        if i==len(B):
            yield tuple(cur);return
        for _ in range(p):
            yield from go(i+1)
            for j,v in enumerate(B[i]):cur[j]=(cur[j]+v)%p
    yield from go(0)

def fw(H,W):return tuple(M[M[W[a]][W[b]]][W[c]] for a,b,c in H)
def solve_commuting(H,W,j):
    n=len(W); candidates={}; ks=[]
    for p in P:
        d=dim[p];B=nullspace(lift_rows(H,W,p,{j}),p,n*d);ks.append(len(B))
        assert p**len(B)<=200000,('test cap',p,len(B))
        C=[]
        for x in enumerate_kernel(B,p,n*d):
            v=tuple(decode[p].get(x[i*d:(i+1)*d],-1) for i in range(n))
            if -1 not in v:C.append(v)
        candidates[p]=C
    old=fw(H,W); answers={}; all_recovered=set()
    for xs in product(*(candidates[p] for p in P)):
        h=[]
        for x in zip(*xs):
            non=[g for g in x if g!=e]
            if len(non)>1:break
            h.append(non[0] if non else e)
        else:
            Z=tuple(M[a][b] for a,b in zip(h,W));y=fw(H,Z)
            assert all(y[k]==old[k] for k in range(len(H)) if k!=j)
            all_recovered.add(Z);answers.setdefault(y[j],Z)
    return ks, [len(candidates[p]) for p in P], answers, all_recovered

W=(e,)*n
ks,cs,answers,recovered=solve_commuting(H,W,j)
assert any(order[x]==5 for x in answers)
print('Identity reference: lifted nullities',ks,'valid single-prime candidates',cs)
print('Commuting repairs: reachable root outputs',len(answers),'including order 5:',sum(order[x]==5 for x in answers),'witnesses:',len(recovered))

# Independent finite exhaustive search using a smallest peeling seed set for the visible rows.
vis=[row for i,row in enumerate(H) if i!=j]
for k in range(n+1):
    for S in combinations(range(n),k):
        known=set(S);steps=[]
        while True:
            poss=next((row for row in vis if sum(v not in known for v in row)==1),None)
            if poss is None:break
            missing=next(v for v in poss if v not in known)
            steps.append((poss,missing));known.add(missing)
        if len(known)==n:break
    else:continue
    break
assert k<=3
brute=set();all_valid=0
for s in product(range(60),repeat=k):
    z=[-1]*n
    for i,x in zip(S,s):z[i]=x
    # Targets are identity, independent of the order of the three slots.
    for (a,b,c),v in steps:
        z[v]=inv[M[z[b]][z[c]]] if v==a else inv[M[z[c]][z[a]]] if v==b else inv[M[z[a]][z[b]]]
    if any(M[M[z[a]][z[b]]][z[c]]!=e for a,b,c in vis):continue
    all_valid+=1
    if any(M[z[a]][z[b]]!=M[z[b]][z[a]] for a,b,c in vis):continue
    brute.add(tuple(z))
assert brute==recovered
print('Independent peeling enumeration:',60**k,'seeds;',all_valid,'visible witnesses;',len(brute),'commuting witnesses; exact agreement.')

# Obstruction to treating every one-line repair as locally commuting.
# Full and punctured incidence ranks coincide at every relevant prime; with W=I,
# any lifted vector solving the visible rows therefore also solves the erased row.
H2=[(2,1,4),(2,0,3),(3,2,4),(3,0,5),(1,0,2),(1,0,5),(5,4,1),(4,5,3)]
n2=6;j2=5;W2=(e,)*n2;Z2=(3,1,4,10,3,9)
assert len(set(map(frozenset,H2)))==len(H2)
assert all(sum(v in row for row in H2)==4 for v in range(n2))
A2=incidence(H2,n2);Ap2=A2[:j2]+A2[j2+1:]
assert [affine_rank(A2,p,n2) for p in P]==[4,4,4]
assert [affine_rank(Ap2,p,n2) for p in P]==[4,4,4]
Y2=fw(H2,Z2)
assert Y2[j2]==11 and order[Y2[j2]]==2
assert all(y==e for i,y in enumerate(Y2) if i!=j2)
print('Noncommuting obstruction: n=6, ranks full/punctured both (4,4,4).')
print('Explicit witness (permutations):',tuple(G[z] for z in Z2),'new root:',G[Y2[j2]])
print('Witness noncommuting visible rows:',[i for i,(a,b,c) in enumerate(H2) if i!=j2 and M[Z2[a]][Z2[b]]!=M[Z2[b]][Z2[a]]])
# Determine the minimum number of noncommuting visible rows for this exact target,
# by enumerating a peeling seed set (an independent calculation).
vis2=H2[:j2]+H2[j2+1:]
for k in range(n2+1):
    for S in combinations(range(n2),k):
        known=set(S);steps=[]
        while True:
            row=next((r for r in vis2 if sum(v not in known for v in r)==1),None)
            if row is None:break
            v=next(v for v in row if v not in known);steps.append((row,v));known.add(v)
        if len(known)==n2:break
    else:continue
    break
assert k<=2
min_b=len(vis2)+1; num=0
for s in product(range(60),repeat=k):
    z=[-1]*n2
    for v,g in zip(S,s):z[v]=g
    for (a,b,c),v in steps:
        z[v]=inv[M[z[b]][z[c]]] if v==a else inv[M[z[c]][z[a]]] if v==b else inv[M[z[a]][z[b]]]
    if fw(H2,z)!=Y2:continue
    num+=1
    min_b=min(min_b,sum(M[z[a]][z[b]]!=M[z[b]][z[a]] for a,b,c in vis2))
assert num>0 and min_b>0
print('Independent enumeration:',60**k,'seeds;',num,'witnesses of target; minimum noncommuting rows:',min_b)
