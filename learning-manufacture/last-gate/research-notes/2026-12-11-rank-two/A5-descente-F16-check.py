"""Finite checks for the F4 ⊂ F16 descent note. No external dependencies."""
from collections import Counter
from itertools import product
from math import gcd

# F16 = F2[t]/(t^4 + t + 1), represented by binary polynomial coefficients.
def mul(a,b):
    z=0
    while b:
        if b&1: z ^= a
        b >>= 1
        a <<= 1
        if a&16: a ^= 0b10011
    return z
T=[[mul(a,b) for b in range(16)] for a in range(16)]
def power(a,k):
    z=1
    while k:
        if k&1: z=T[z][a]
        a=T[a][a]; k>>=1
    return z
K=[a for a in range(16) if power(a,4)==a]
assert len(K)==4
I=(1,0,0,1)
def mm(A,B):
    a,b,c,d=A; e,f,g,h=B
    return (T[a][e]^T[b][g], T[a][f]^T[b][h], T[c][e]^T[d][g], T[c][f]^T[d][h])
def det(A):
    a,b,c,d=A
    return T[a][d]^T[b][c]
def inv(A):
    a,b,c,d=A
    return (d,b,c,a)
def mpow(A,k):
    R=I
    while k:
        if k&1: R=mm(R,A)
        A=mm(A,A); k>>=1
    return R
G=[A for A in product(K,repeat=4) if det(A)==1]
L=[A for A in product(range(16),repeat=4) if det(A)==1]
assert len(G)==60 and len(L)==4080
S=[A for A in L if A!=I and mpow(A,17)==I]
Sset=set(S)
counts={Y:sum(mm(inv(P),Y) in Sset for P in S) for Y in G}
assert min(counts.values())>0
print('F4 subfield:',K)
print('group sizes:',len(G),len(L),'elements of order 17:',len(S))
print('ordered decompositions Y=P Q, P,Q of order 17:', sorted(Counter(counts.values()).items()))
print('gcd(119,60)=',gcd(119,60),'base elements satisfying P^119=I:',sum(mpow(A,119)==I for A in G))
U=(1,1,0,1); V=(1,0,1,1)
centralizer=[A for A in L if mm(A,U)==mm(U,A) and mm(A,V)==mm(V,A)]
assert centralizer==[I]
print('centralizer of the two base unipotents in SL2(F16):',centralizer)
# Check the two possible normalized irreducible polynomials X^2+sX+1.
for s in K[1:]:
    roots=[a for a in range(16) if T[a][a]^T[s][a]^1==0]
    print('s=',s,'roots in F16:',roots,'base roots:',[a for a in roots if a in K])
    if s!=1:
        assert len(roots)==2 and all(a not in K for a in roots)
        assert all(power(a,4)==(a^s) for a in roots)
        # Unique K-linear map ell with ell(1)=1, ell(theta)=0.
        theta=roots[0]
        ell={a^T[b][theta]:a for a in K for b in K}
        assert len(ell)==16 and ell[T[theta][theta]]==1
        assert all(ell[T[a^T[b][theta]][c^T[d][theta]]]==(T[a][c]^T[b][d]) for a,b,c,d in product(K,repeat=4))
print('All checks passed.')
