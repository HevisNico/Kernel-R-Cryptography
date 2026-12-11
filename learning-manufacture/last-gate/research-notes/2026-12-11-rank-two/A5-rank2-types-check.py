"""Exact checks for Kernel-R increment 04. Standard library only.
K=F4, encoded 0,1,w,w+1 as 0,1,2,3.
Checks two explicit counterexamples; no claims about asymptotic complexity.
"""
from itertools import product
from collections import Counter
F=range(4)
def mul(a,b):
    p=0
    for i in range(2):
        if b>>i&1:p^=a<<i
    return p^7 if p&4 else p
I=(1,0,0,1); O=(0,0,0,0); N=(0,1,0,0)
def add(A,B):return tuple(a^b for a,b in zip(A,B))
def sm(t,A):return tuple(mul(t,a) for a in A)
def mm(A,B):
    a,b,c,d=A;e,f,g,h=B
    return (mul(a,e)^mul(b,g),mul(a,f)^mul(b,h),mul(c,e)^mul(d,g),mul(c,f)^mul(d,h))
def det(A):a,b,c,d=A;return mul(a,d)^mul(b,c)
def adj(A):a,b,c,d=A;return (d,b,c,a)
def local(A,B):
    assert all(det(a)^det(b)==1 for a,b in zip(A,B))
    for i in range(3):
        j,k=(i+1)%3,(i+2)%3
        assert add(mm(A[i],A[j]),mm(B[i],B[j]))==adj(A[k])
    return [l for l in product(F,repeat=3)
            if all(det(add(a,sm(t,b)))==1 for a,b,t in zip(A,B,l))
            and mm(mm(add(A[0],sm(l[0],B[0])),add(A[1],sm(l[1],B[1]))),add(A[2],sm(l[2],B[2])))==I]
# Incompatible local choices, though all lists and local relations nonempty.
A0=[O,N,I]; B0=[I,I,N]
A1=[(1,0,0,0),(0,1,0,1),I]; B1=[I,(1,1,0,1),N]
assert local(A0,B0)==[(1,1,1)]
assert local(A1,B1)==[(2,2,2),(3,3,3)]
# Build a simple 4-regular host, 4 centres shared between both types.
H=[]; A=[]; B=[]
for As,Bs in [(A0,B0),(A1,B1)]:
    A.extend([As[0]]*2+[As[1]]*2)
    B.extend([Bs[0]]*2+[Bs[1]]*2)
A.extend([I]*4); B.extend([N]*4)
for typ,i,j,k in product(range(2),range(2),range(2),range(2)):
    H.append((4*typ+i,4*typ+2+j,8+(2*i+j+k)%4))
assert len(H)==len(set(tuple(sorted(h)) for h in H))==16
assert Counter(v for h in H for v in h)=={v:4 for v in range(12)}
for h in H: assert local([A[v] for v in h],[B[v] for v in h])
assert all(any(det(add(a,sm(t,b)))==1 for t in F) for a,b in zip(A,B))
# Intersection of the forced centre choices is empty.
for v in range(8,12):
    poss=set(F)
    for h in H:
        if v in h:
            poss&={r[h.index(v)] for r in local([A[i] for i in h],[B[i] for i in h])}
    assert not poss
print('Mixed type host: 12 vertices, 16 triples, all degrees 4; all lists and local relations nonempty; globally inconsistent lists.')
# All blocks invertible and all lists empty, on any host with target I.
# W=A+tB over K[t]/(t^2+w*t+1) has order 3.
A=(0,0,2,1); B=(0,1,1,0)
assert det(B)==1
assert local([A]*3,[B]*3)==[]
assert not any(det(add(A,sm(t,B)))==1 for t in F)
print('Constant bad-type example: each local relaxation feasible, each list empty; base witness all I.')
print('All exact checks passed.')
