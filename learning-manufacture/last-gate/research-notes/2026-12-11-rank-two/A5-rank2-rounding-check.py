"""Exact local rank-two rounding checks in SL2(F4). No dependencies."""
from itertools import product
from collections import Counter, defaultdict
T=((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
I=(1,0,0,1)
Z=(0,0,0,0)
def add(a,b): return tuple(x^y for x,y in zip(a,b))
def sm(c,a): return tuple(T[c][x] for x in a)
def mm(A,B):
 a,b,c,d=A; e,f,g,h=B
 return (T[a][e]^T[b][g],T[a][f]^T[b][h],T[c][e]^T[d][g],T[c][f]^T[d][h])
def det(A): a,b,c,d=A; return T[a][d]^T[b][c]
def adj(A): a,b,c,d=A; return (d,b,c,a)
G=[a for a in product(range(4),repeat=4) if det(a)==1]
# In the two-root case, U=A+wB, V=A+w^2 B. X = w^2 UU^T + w VV^T.
# Gauge U=(I,I,S), public RHS I. Solve first projected equation for V_c.
# w=2, w^2=3, w^2/w=w=2.
patterns=Counter(); bydistinct=defaultdict(Counter); witnesses={}
for S,P,Q in product(G,repeat=3):
 Rinv=add(mm(P,Q),sm(2,add(I,adj(S))))
 if det(Rinv)!=1: continue
 R=adj(Rinv)
 if add(sm(3,S),sm(2,mm(Q,R)))!=add(sm(3,I),sm(2,adj(P))): continue
 if add(sm(3,S),sm(2,mm(R,P)))!=add(sm(3,I),sm(2,adj(Q))): continue
 pairs=((I,P),(I,Q),(S,R))
 mask=sum(1<<j for j,bs in enumerate(product(range(2),repeat=3)) if mm(mm(pairs[0][bs[0]],pairs[1][bs[1]]),pairs[2][bs[2]])==I)
 distinct=tuple(a!=b for a,b in pairs)
 patterns[mask]+=1; bydistinct[distinct][mask]+=1
 witnesses.setdefault(mask,(S,P,Q,R))
print('feasible normalized triples:',sum(patterns.values()))
print('relation masks, counts:', sorted(patterns.items()))
print('all candidates distinct:', sorted(bydistinct[(True,True,True)].items()))
for m,c in sorted(patterns.items()):
 rows=[bs for j,bs in enumerate(product(range(2),repeat=3)) if m>>j&1]
 aff=not rows or all(tuple(a^b^c for a,b,c in zip(x,y,z)) in rows for x,y,z in product(rows,repeat=3))
 print(f'{m:02x}', rows, 'affine:',aff,'count:',c,'sample:',witnesses[m] if not aff else '')
