"""Finite descent check and explicit counterexample to unconditional rank-two rounding.
F16 = F2[t]/(t^4+t+1). All arithmetic exact; standard library only.
"""
from itertools import product
from collections import Counter

def mul(a,b):
    z=0
    while b:
        if b&1: z^=a
        b>>=1; a<<=1
        if a&16: a^=19
    return z
T=[[mul(a,b) for b in range(16)] for a in range(16)]
K=[a for a in range(16) if T[T[a][a]][T[a][a]]==a]
I=(1,0,0,1); O=(0,0,0,0)
def add(a,b): return tuple(x^y for x,y in zip(a,b))
def sm(t,a): return tuple(T[t][x] for x in a)
def mm(A,B):
    a,b,c,d=A; e,f,g,h=B
    return (T[a][e]^T[b][g], T[a][f]^T[b][h], T[c][e]^T[d][g], T[c][f]^T[d][h])
def det(A): a,b,c,d=A; return T[a][d]^T[b][c]
def adj(A): a,b,c,d=A; return (d,b,c,a)
def mat(t,n):return add(I,sm(t,n))
N=[A for A in product(K,repeat=4) if det(A)==0 and A[0]==A[3]]
assert len(N)==16
for s in K[2:]:
    theta=next(a for a in range(16) if T[a][a]^T[s][a]^1==0)
    assert theta not in K and T[theta][theta^s]==1
    count=0
    for ns in product(N,repeat=3):
        y=mm(mm(mat(theta,ns[0]),mat(theta,ns[1])),mat(theta,ns[2]))
        if all(a in K for a in y):
            count+=1
            assert y==I
    assert count==76
    print('s=',s,'nilpotent triples=',len(N)**3,'base products=',count,'all identity')
    # Extension witness with base target I but no base candidate in first two lines.
    a=[(0,0,0,s),(s,0,0,0),I]; b=[I,I,O]
    w=[add(x,sm(theta,z)) for x,z in zip(a,b)]
    assert all(det(x)==1 for x in w)
    assert mm(mm(w[0],w[1]),w[2])==I
    assert all(det(x)^det(z)==1 for x,z in zip(a,b))
    for i in range(3):
        j=(i+1)%3; k=(i+2)%3
        assert add(mm(a[i],a[j]),mm(b[i],b[j]))==adj(a[k])
    lists=[[l for l in K if det(add(x,sm(l,z)))==1] for x,z in zip(a,b)]
    assert list(map(len,lists))==[0,0,4]
    print('  counterexample: determinant-compatible parameter counts',list(map(len,lists)))
# A simple 4-regular host on 12 vertices, 16 triples: all targets I.
H=[(i,4+j,8+(i+j)%4) for i in range(4) for j in range(4)]
assert len(set(tuple(sorted(h)) for h in H))==16
assert Counter(v for h in H for v in h)=={v:4 for v in range(12)}
print('Tripartite host: 12 vertices, 16 distinct triples, all degrees four.')
print('All checks passed.')
