"""Exact A5 projective-coset checks and quotient-hull decoder.
All computations use integer finite-group tables and arithmetic modulo 3.
"""
from itertools import permutations, product
from collections import Counter, defaultdict
import random, json
import numpy as np

G=[p for p in permutations(range(5)) if sum(p[i]>p[j] for i in range(5) for j in range(i+1,5))%2==0]
idx={g:i for i,g in enumerate(G)}; e=idx[tuple(range(5))]
M=[[idx[tuple(a[b[i]] for i in range(5))] for b in G] for a in G]
inv=[row.index(e) for row in M]
order=[1 if a==e else 2 if M[a][a]==e else 3 if M[M[a][a]][a]==e else 5 for a in range(60)]
S=[[a for a in range(60) if G[a][p]==p] for p in range(5)]
N=[[a for a in s if order[a]<=2] for s in S]
gen=[next(a for a in s if order[a]==3) for s in S]
coord=[{M[t][g]:i for i,g in enumerate([e,b,M[b][b]]) for t in n} for n,b in zip(N,gen)]
assert all(len(C)==12 for C in coord)
assert all(coord[p][M[a][b]]==(coord[p][a]+coord[p][b])%3 for p in range(5) for a in S[p] for b in S[p])

def rref(A,p=3,ncols=None):
 A=np.asarray(A,dtype=np.int64).copy()%p
 if A.ndim!=2: raise ValueError(A.shape)
 r=0; piv=[]
 for j in range(A.shape[1] if ncols is None else ncols):
  hits=np.nonzero(A[r:,j])[0]
  if len(hits)==0: continue
  i=r+hits[0]; A[[r,i]]=A[[i,r]]; A[r]=A[r]*pow(int(A[r,j]),-1,p)%p
  factors=A[:,j].copy(); factors[r]=0
  affected=np.flatnonzero(factors)
  A[affected]=(A[affected]-factors[affected,None]*A[r])%p
  piv.append(j);r+=1
  if r==len(A): break
 return A,piv

def null_basis(A,d,p=3):
 A=np.array(A,dtype=np.int64).reshape(-1,d)
 R,piv=rref(A,p); F=[i for i in range(d) if i not in piv];B=[]
 for k in F:
  x=np.zeros(d,dtype=np.int64); x[k]=1
  for i,j in enumerate(piv):x[j]=-R[i,k]%p
  B.append(x)
 return B

def hull_rows(points,d,p=3):
 points=list(points)
 if not points:return None
 base=np.array(points[0]); D=[(np.array(x)-base)%p for x in points[1:]]
 return [(r,int(r@base%p)) for r in null_basis(D,d,p)]

def finite_checks():
 counts=Counter()
 for a,b,c in product(range(5),repeat=3):
  P=(a,b,c); rel=[(x,y,inv[M[x][y]]) for x in S[a] for y in S[b] if inv[M[x][y]] in S[c]]
  C=Counter(tuple(coord[p][u] for p,u in zip(P,t)) for t in rel)
  distinct=len(set(P))
  assert (len(rel),len(C),set(C.values()))=={1:(144,9,{16}),2:(36,9,{4}),3:(27,27,{1})}[distinct]
  if distinct!=3:
   assert len(hull_rows(C,3))==1
   assert all(int(x)!=0 for x in hull_rows(C,3)[0][0])
  counts[distinct]+=1
 print('125 transported stabilizer triples:',dict(counts),flush=True)
 # Projected single images of p_v, arbitrary p and Y; evaluate all using transitivity
 for y in range(60):
  P=(0,0,0); relations=defaultdict(list)
  for a,b in product(range(60),repeat=2):
   c=M[inv[M[a][b]]][y]
   relations[(G[a][0],G[b][0],G[c][0])].append((a,b,c))
  for q in product(range(5),repeat=3):
   t=sum([q[2]==0,q[1]==0,q[0]==G[y][0]])
   assert len(relations[q])=={0:27,1:36,2:0,3:144}[t]
 print('60*125 projected image tuples: all counts verified',flush=True)

def host(n,rng):
 while True:
  s=list(range(n))*4; rng.shuffle(s); H=[tuple(s[i:i+3]) for i in range(0,len(s),3)]
  if all(len(set(j))==3 for j in H) and len({tuple(sorted(j)) for j in H})==len(H):return H

def line_relations(H,Y,lists):
 rel=[]
 for (a,b,c),y in zip(H,Y):
  cs=set(lists[c]); rr=[]
  for x,z in product(lists[a],lists[b]):
   w=M[inv[M[x][z]]][y]
   if w in cs:rr.append((x,z,w))
  if not rr:return None
  rel.append(rr)
 return rel

def quotient_hull(H,Y,p,q,stars=True):
 n=len(p); lists=[[g for g in range(60) if G[g][a]==b] for a,b in zip(p,q)]
 ex=[{g:coord[q[v]][M[g][inv[L[0]]]] for g in L} for v,L in enumerate(lists)]
 rel=line_relations(H,Y,lists)
 if rel is None:return None
 rows=[]; incidence=[[] for _ in range(n)]
 for j,(vs,rr) in enumerate(zip(H,rel)):
  for v in vs:incidence[v].append(j)
  pts={tuple(ex[v][g] for v,g in zip(vs,r)) for r in rr}
  for r,b in hull_rows(pts,3):
   x=np.zeros(n+1,dtype=np.int64);x[list(vs)]=r;x[-1]=b;rows.append(x)
 R,piv=rref(np.array(rows,dtype=np.int64).reshape(-1,n+1),ncols=n)
 if any(r[-1] for r in R[len(piv):]):return None
 line_rank=len(piv)
 if stars:
  for v,js in enumerate(incidence):
   others=[w for j in js for w in H[j] if w!=v]
   if len(set(others))!=len(others):continue
   d=1+len(others); base=None; diff=[]
   for g in lists[v]:
    pairs=[]
    for j in js:
     vs=H[j];vi=vs.index(v)
     ps=sorted({tuple(ex[w][h] for w,h in zip(vs,r) if w!=v) for r in rel[j] if r[vi]==g})
     if not ps:break
     pairs.append(ps)
    else:
     b=np.array([ex[v][g]]+[h for ps in pairs for h in ps[0]],dtype=np.int64)
     if base is None:base=b
     else:diff.append((b-base)%3)
     for i,ps in enumerate(pairs):
      for u in ps[1:]:
       x=np.zeros(d,dtype=np.int64);x[1+2*i:3+2*i]=(np.array(u)-ps[0])%3;diff.append(x)
   if base is None:return None
   for r in null_basis(diff,d):
    x=np.zeros(n+1,dtype=np.int64);x[[v]+others]=r;x[-1]=int(r@base%3);rows.append(x)
 R,piv=rref(np.array(rows,dtype=np.int64).reshape(-1,n+1),ncols=n)
 if any(r[-1] for r in R[len(piv):]):return None
 return n-line_rank,n-len(piv),R,piv,lists,ex


def affine_solutions(R,piv,n,p):
 free=[i for i in range(n) if i not in piv]
 for values in product(range(p),repeat=len(free)):
  x=np.zeros(n,dtype=np.int64); x[free]=values
  for i,j in enumerate(piv): x[j]=(R[i,-1]-R[i,:n]@x)%p
  yield x

def translation_solve(H,Y,lists):
 # Each four-letter list is a V4 coset. Encode relative corrections by 2 bits.
 n=len(lists); enc=[]; dec=[]
 for L in lists:
  assert len(L)==4
  B=L[0]; a=M[L[1]][inv[B]]; b=M[L[2]][inv[B]]
  D=[B,M[a][B],M[b][B],M[M[a][b]][B]]; assert set(D)==set(L)
  dec.append(D); enc.append({g:(i&1,i>>1) for i,g in enumerate(D)})
 rel=line_relations(H,Y,lists)
 if rel is None:return None
 rows=[]
 for vs,rr in zip(H,rel):
  pts={tuple(x for v,g in zip(vs,r) for x in enc[v][g]) for r in rr}
  hr=hull_rows(pts,6,2)
  assert len(pts)==2**(6-len(hr)) # actual relation is affine, not just its hull
  for r,b in hr:
   x=np.zeros(2*n+1,dtype=np.int64)
   x[[2*v+i for v in vs for i in range(2)]]=r; x[-1]=b;rows.append(x)
 R,piv=rref(np.array(rows,dtype=np.int64).reshape(-1,2*n+1),2,ncols=2*n)
 if any(r[-1] for r in R[len(piv):]):return None
 x=next(affine_solutions(R,piv,2*n,2))
 W=[dec[v][int(x[2*v]+2*x[2*v+1])] for v in range(n)]
 assert all(M[M[W[a]][W[b]]][W[c]]==y for (a,b,c),y in zip(H,Y))
 return W

def solve(H,Y,p,q):
 out=quotient_hull(H,Y,p,q)
 if out is None:return None,None
 L,K,R,P,lists,ex=out
 for s in affine_solutions(R,P,len(p),3):
  V=[[g for g in L_v if ex[v][g]==s[v]] for v,L_v in enumerate(lists)]
  w=translation_solve(H,Y,V)
  if w is not None:
   assert all(G[g][a]==b for g,a,b in zip(w,p,q));return w,(L,K)
 return None,(L,K)

def exact_small(H,Y,p,q):
 # Choose a smallest seed set that peels; exhaust all 12-valued guesses there.
 from itertools import combinations
 n=len(p); lists=[[g for g in range(60) if G[g][a]==b] for a,b in zip(p,q)]
 schedule=None
 for k in range(n+1):
  for S0 in combinations(range(n),k):
   K=set(S0); sched=[]
   while True:
    found=False
    for j,vs in enumerate(H):
     D=set(vs)-K
     if len(D)==1:
      v=D.pop();K.add(v);sched.append((j,v));found=True
    if not found:break
   if len(K)==n:schedule=(S0,sched);break
  if schedule:break
 S0,sched=schedule
 for values in product(*(lists[v] for v in S0)):
  w=[None]*n
  for v,g in zip(S0,values):w[v]=g
  for j,v in sched:
   a,b,c=H[j];y=Y[j]
   if v==a:g=M[M[y][inv[w[c]]]][inv[w[b]]]
   elif v==b:g=M[M[inv[w[a]]][y]][inv[w[c]]]
   else:g=M[M[inv[w[b]]][inv[w[a]]]][y]
   if g not in lists[v]:break
   w[v]=g
  else:
   if all(M[M[w[a]][w[b]]][w[c]]==y for (a,b,c),y in zip(H,Y)):return w
 return None


def local_unit_direction():
 # Depth-two primal tree around vertex 0. A cyclic rotation puts vertex 0 first.
 H=[];p=[0]; parents=[]
 for i in range(4):
  a=len(p);b=a+1;p.extend([1,2]);parents.extend([a,b]);H.append((0,a,b))
 for v in parents:
  for i in range(3):
   a=len(p);b=a+1;p.extend([p[v],p[v]]);H.append((v,a,b))
 n=len(p); assert n==57 and len(H)==28
 out=quotient_hull(H,[e]*len(H),p,p)
 assert out is not None
 L,K,R,P,lists,ex=out
 assert np.all(R[:,0]==0) # unit at root is a homogeneous direction
 print('explicit 57-vertex local pattern: root unit vector in star kernel',flush=True)
 return {'n':n,'m':len(H),'line_nullity':L,'star_nullity':K,'root_unit':True}

def two_mark_closure(H,U,n):
 S={i for i,j in enumerate(H) if any(v in U for v in j)}
 C=set(); marked=set(S); incidence=[set() for _ in range(n)]
 for j,vs in enumerate(H):
  for v in vs:incidence[v].add(j)
 while True:
  v=next((v for v in range(n) if v not in C and len(incidence[v]&marked)>=2),None)
  if v is None:break
  C.add(v); marked|=incidence[v]
 return S,C,marked

def erasure_solve(H,Y,lists,U):
 # lists[v] is an actual four-letter V4 coset for v outside U.
 # No list is used at v in U. Full feasibility of the punctured problem is affine.
 n=len(lists); S,C,marked=two_mark_closure(H,U,n)
 V=[v for v in range(n) if v not in U];ix={v:i for i,v in enumerate(V)}
 enc={};dec={}
 for v in V:
  L=lists[v];B=L[0];a=M[L[1]][inv[B]];b=M[L[2]][inv[B]]
  D=[B,M[a][B],M[b][B],M[M[a][b]][B]];assert set(D)==set(L)
  dec[v]=D;enc[v]={g:(i&1,i>>1) for i,g in enumerate(D)}
 rows=[];d=2*len(V)
 for j,(vs,y) in enumerate(zip(H,Y)):
  if j in S:continue
  a,b,c=vs;pts=[]
  for g,h in product(lists[a],lists[b]):
   k=M[inv[M[g][h]]][y]
   if k in enc[c]:pts.append(enc[a][g]+enc[b][h]+enc[c][k])
  if not pts:return None,{'status':'NO_lists','s':len(S),'c':len(C)}
  hr=hull_rows(pts,6,2);assert len(pts)==2**(6-len(hr))
  for r,b0 in hr:
   x=np.zeros(d+1,dtype=np.int64);x[[2*ix[v]+i for v in vs for i in range(2)]]=r;x[-1]=b0;rows.append(x)
 R,piv=rref(np.array(rows,dtype=np.int64).reshape(-1,d+1),2,ncols=d)
 if any(r[-1] for r in R[len(piv):]):return None,{'status':'NO_lists','s':len(S),'c':len(C)}
 x0=next(affine_solutions(R,piv,d,2));free=[k for k in range(d) if k not in piv]
 outside=sorted(set(range(n))-C); assert not set(outside)&U
 cols=[2*ix[v]+i for v in outside for i in range(2)]
 basis=[]
 for k in free:
  x=np.zeros(d,dtype=np.int64);x[k]=1
  for i,j in enumerate(piv):x[j]=R[i,k]
  basis.append(x[cols])
 B,pv=rref(np.array(basis,dtype=np.int64).reshape(len(free),len(cols)),2)
 B=B[:len(pv)];k=len(pv)
 result={'s':len(S),'c':len(C),'full_nullity':len(free),'projected_nullity':k}
 # Peeling schedule depends only on H,C. If not peelable the restricted guarantee fails.
 unknown=set(C);sched=[]
 while unknown:
  for j,vs in enumerate(H):
   d0=set(vs)&unknown
   if len(d0)==1:
    v=d0.pop();unknown.remove(v);sched.append((j,v));break
  else:return None,{**result,'status':'UNKNOWN_nonpeelable'}
 if k>12:return None,{**result,'status':'UNKNOWN_cap'}
 for coefficients in product(range(2),repeat=k):
  x=x0[cols].copy()
  for u,row in zip(coefficients,B):
   if u:x^=row
  w=[None]*n
  for i,v in enumerate(outside):w[v]=dec[v][int(x[2*i]+2*x[2*i+1])]
  for j,v in sched:
   a,b,c=H[j];y=Y[j]
   if v==a:g=M[M[y][inv[w[c]]]][inv[w[b]]]
   elif v==b:g=M[M[inv[w[a]]][y]][inv[w[c]]]
   else:g=M[M[inv[w[b]]][inv[w[a]]]][y]
   w[v]=g
  if all(w[v] in lists[v] for v in V) and all(M[M[w[a]][w[b]]][w[c]]==y for (a,b,c),y in zip(H,Y)):
   return w,{**result,'status':'YES'}
 return None,{**result,'status':'NO_lists'}

def erasure_benchmark():
 rng=random.Random(1899);n=600;H=host(n,rng);W=[rng.randrange(60) for _ in range(n)];Y=[M[M[W[a]][W[b]]][W[c]] for a,b,c in H]
 p=[rng.randrange(5) for _ in range(n)];q=[G[g][a] for g,a in zip(W,p)];lists=[]
 for v in range(n):
  L=[g for g in range(60) if G[g][p[v]]==q[v]];B=L[0];s0=coord[q[v]][M[W[v]][inv[B]]]
  lists.append([g for g in L if coord[q[v]][M[g][inv[B]]]==s0])
 # Choose disjoint incident stars when possible. Erasing one other vertex on each
 # of a centre's four lines isolates that centre in the punctured problem.
 centres=[];used=set();U=set();results=[]
 for v in range(n):
  if v in used:continue
  js=[j for j in H if v in j];neighbors=[u for j in js for u in j if u!=v]
  if len(set(neighbors))!=8 or set(neighbors)&used:continue
  centres.append(v);used.update(neighbors);used.add(v)
  U.update(next(u for u in j if u!=v) for j in js)
  if len(centres) in (1,2,4,8):
   w,row=erasure_solve(H,Y,lists,U);row.update({'centres':len(centres),'erasures':len(U),'same_as_planted':w==W})
   results.append(row);print('erasure',row,flush=True)
   assert row['full_nullity']>=2*len(centres) if 'full_nullity' in row else True
   if row['status']=='YES':assert w is not None
  if len(centres)==8:break
 return results

if __name__=='__main__':
 finite_checks()
 results=[]
 for n in (30,60,120,300):
  rng=random.Random(1800+n)
  for k in range(8):
   H=host(n,rng); W=[rng.randrange(60) for _ in range(n)]; Y=[M[M[W[a]][W[b]]][W[c]] for a,b,c in H]
   p=[rng.randrange(5) for _ in range(n)];q=[G[g][a] for g,a in zip(W,p)]
   w,ranks=solve(H,Y,p,q)
   assert w is not None
   L,K=ranks
   results.append({'n':n,'trial':k,'line_nullity':L,'star_nullity':K,'verified':True,'same_as_planted':w==W})
  print('n',n,[(x['line_nullity'],x['star_nullity']) for x in results if x['n']==n],flush=True)
 rng=random.Random(1888); small=[]
 for k in range(36):
  n=6;H=host(n,rng); W=[rng.randrange(60) for _ in range(n)];Y=[M[M[W[a]][W[b]]][W[c]] for a,b,c in H];p=[rng.randrange(5) for _ in range(n)];q=[G[g][a] for g,a in zip(W,p)]
  if k%3==1:
   q[0]=(q[0]+1)%5
  if k%3==2:
   Y=[rng.randrange(60) for _ in H]
   # Choose publicly compatible q by avoiding every distinguished output at each vertex.
   forbidden=[set() for _ in range(n)]
   for (a,b,c),y in zip(H,Y):forbidden[a].add(G[y][p[c]]);forbidden[b].add(p[a]);forbidden[c].add(p[b])
   q=[next(x for x in range(5) if x not in F) for F in forbidden]
   assert line_relations(H,Y,[[g for g in range(60) if G[g][a]==b] for a,b in zip(p,q)]) is not None
  w,_=solve(H,Y,p,q); ref=exact_small(H,Y,p,q)
  assert (w is None)==(ref is None)
  small.append({'case':k,'mode':['planted','changed_hint','public_local_anchors'][k%3],'compatible':w is not None})
 print('verified planted:',len(results),'same as planted:',sum(x['same_as_planted'] for x in results),flush=True)
 print('small exhaustive agreement:',len(small),Counter((x['mode'],x['compatible']) for x in small),flush=True)
 pattern=local_unit_direction();erasure=erasure_benchmark()
 import argparse
 ap=argparse.ArgumentParser();ap.add_argument('--out',default='Kernel-R-increment-18-projective-quotient-results.json');args=ap.parse_args()
 open(args.out,'w').write(json.dumps({'planted':results,'small':small,'local_pattern':pattern,'erasure':erasure},indent=2)+'\n')
