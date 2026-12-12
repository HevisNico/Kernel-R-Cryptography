"""Exact local verification and finite rank tests for increment 05.
F4 = F2[w]/(w^2+w+1), elements encoded 0,1,2,3. No dependencies.
"""
from itertools import product
from collections import Counter
from random import Random
F=range(4)
def mul(a,b):
    p=0
    for i in range(2):
        if b>>i&1:p^=a<<i
    return p^7 if p&4 else p
M=[[mul(a,b) for b in F] for a in F]
I=(1,0,0,1); O=(0,0,0,0)
def add(a,b):return tuple(x^y for x,y in zip(a,b))
def sm(t,a):return tuple(M[t][x] for x in a)
def mm(A,B):
    a,b,c,d=A;e,f,g,h=B
    return (M[a][e]^M[b][g],M[a][f]^M[b][h],M[c][e]^M[d][g],M[c][f]^M[d][h])
def det(A):a,b,c,d=A;return M[a][d]^M[b][c]
def adj(A):a,b,c,d=A;return (d,b,c,a)
def tr(A):return A[0]^A[3]
G=[a for a in product(F,repeat=4) if det(a)==1]
Lie=[a for a in product(F,repeat=4) if tr(a)==0]
Nil=[a for a in Lie if det(a)==0]
assert (len(G),len(Lie),len(Nil))==(60,64,16)
# D=I at the three sites. Given C1,C3, first Newton equation fixes C2.
counts=Counter(); checked=0
for T in G:
    N=add(T,I); inv=adj(T)
    for C1,C3 in product(Lie,repeat=2):
        C2=add(add(I,C1),mm(T,add(I,C3)))
        good=(tr(C2)==0 and add(add(I,C2),C3)==mm(add(I,C1),T)
              and add(add(inv,mm(C3,inv)),mm(inv,C1))==add(I,C2))
        if T==I:
            predicted=True
        elif tr(T)==0:
            predicted=any(C1==sm(x,N) and C3==sm(z,N) for x,z in product(F,repeat=2))
        else:
            predicted=False
        assert good==predicted, (T,C1,C2,C3,good,predicted)
        checked+=1
        if good:
            counts['identity' if T==I else 'involution']+=1
            if all(det(c)==0 for c in (C1,C2,C3)):
                assert mm(mm(add(I,C1),add(I,C2)),add(I,C3))==T
print('Local Newton tests:',checked, 'feasible configurations:',dict(counts))
# Construct five nilpotent lines and exact conjugation monomial matrices.
reps=[]; coords={}
for a in Nil:
    if a==O or a in coords:continue
    i=len(reps);reps.append(a)
    for c in (1,2,3):coords[sm(c,a)]=(i,c)
assert len(reps)==5 and len(coords)==15
Ad={g:[coords[mm(mm(g,a),adj(g))] for a in reps] for g in G}
assert all(len({i for i,c in t})==5 for t in Ad.values())
for g,h in product(G,repeat=2):
    for k in range(5):
        j,a=Ad[h][k]; i,b=Ad[g][j]
        assert Ad[mm(g,h)][k]==(i,M[a][b])
print('Monomial lift:',len(G)**2*5,'composition checks.')
# Exact dense elimination on F4; small synthetic configuration-model hosts.
def rank(rows,ncols):
    rows=[bytearray(x) for x in rows]; k=0
    for j in range(ncols):
        p=next((i for i in range(k,len(rows)) if rows[i][j]),None)
        if p is None:continue
        rows[k],rows[p]=rows[p],rows[k]
        a=rows[k][j]; inv=next(b for b in (1,2,3) if M[a][b]==1)
        if a!=1:rows[k]=bytearray(M[inv][v] for v in rows[k])
        for i in range(k+1,len(rows)):
            a=rows[i][j]
            if a:
                p=rows[k]; r=rows[i]; tab=M[a]
                for c in range(j,ncols):r[c]^=tab[p[c]]
        k+=1
        if k==len(rows):break
    return k
def sample_host(n,rng):
    while True:
        slots=list(range(n))*4; rng.shuffle(slots)
        h=[tuple(slots[i:i+3]) for i in range(0,len(slots),3)]
        if all(len(set(e))==3 for e in h) and len({tuple(sorted(e)) for e in h})==len(h):return h

def lifted_rows(H,D):
    n=len(D); rows=[]
    for e in H:
        R=[bytearray(5*n) for _ in range(5)]; p=I
        for v in e:
            for k,(i,c) in enumerate(Ad[p]):R[i][5*v+k]^=c
            p=mm(p,D[v])
        rows.extend(R)
    return rows
rng=Random(20261211)
for n in (30,60):
    nulls=[]
    for t in range(6):
        H=sample_host(n,rng); D=[rng.choice(G) for _ in range(n)]
        nulls.append(5*n-rank(lifted_rows(H,D),5*n))
    print(f'n={n}: six independent host/diagonal draws, nullities {nulls}')
print('All exact checks passed.')
