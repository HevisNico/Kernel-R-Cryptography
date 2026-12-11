"""Finite checks for increment 08. Standard library only, standalone.
This verifies instances of the reductions, not an asymptotic circuit lower bound.
R=1, B=2 encode the two nilpotent directions over F2.
"""
from itertools import product
from collections import Counter, defaultdict
from random import Random
from functools import lru_cache
R,B=1,2
I=(1,0,0,1)
class Host:
    def __init__(self): self.n=0; self.rows=[]
    def var(self):
        x=self.n; self.n+=1; return x
    def row(self,a,b,c,y=0):
        assert len({a,b,c})==3 and y in (0,R,B)
        self.rows.append((a,b,c,y))
    def zero(self,v,sol):
        r,s,t,u=[self.var() for _ in range(4)]
        self.row(v,r,s,R); self.row(v,t,u,B)
        sol.update({v:0,r:R,s:0,t:B,u:0})

def true_lit(l,x): return x[abs(l)-1]==int(l>0)
def sat(phi,x): return all(any(true_lit(l,x) for l in c) for c in phi)
def switch(phi,n):
    s=n+1; p=n+2; q=n+3
    out=[]
    for i,(l1,l2,l3) in enumerate(phi):
        t=n+4+i
        out.extend([(-s,l1,t),(-t,l2,l3)])
    out.extend([(s,ap*p,aq*q) for ap,aq in product((1,-1),repeat=2)])
    return out,n+3+len(phi)

def base(phi,n,x,allow_false):
    H=Host(); z={}; o=H.var(); H.zero(o,z)
    pos=[]; neg=[]
    for bit in x:
        p,q=H.var(),H.var(); pos.append(p); neg.append(q)
        H.row(p,q,o,R); z[p]=R*(1-bit); z[q]=R*bit
    for c in phi:
        bs=[H.var() for _ in range(3)]; H.row(*bs,B)
        idx=next((i for i,l in enumerate(c) if true_lit(l,x)),None)
        if idx is None:
            assert allow_false
            idx=0
        for i,l in enumerate(c):
            v=pos[l-1] if l>0 else neg[-l-1]; h=H.var()
            z[bs[i]]=B*int(i==idx); z[h]=z[v]^z[bs[i]]
            H.row(v,bs[i],h)
    return H,z

def split(H,z):
    J=Host(); w={}; occ=[[] for _ in range(H.n)]
    for a,b,c,y in H.rows:
        vs=[]
        for v in (a,b,c):
            x=J.var(); occ[v].append(x); w[x]=z[v]; vs.append(x)
        J.row(*vs,y)
    for xs in occ:
        for a,b in zip(xs,xs[1:]):
            o=J.var(); J.zero(o,w); J.row(a,b,o)
    deg=Counter(v for *xs,y in J.rows for v in xs)
    assert all(1<=deg[v]<=3 for v in range(J.n))
    return J,w

def pad(J,w):
    H=Host(); z={}; copies=[[H.var() for _ in range(J.n)] for _ in range(4)]
    for cp in copies:
        for a,b,c,y in J.rows: H.row(cp[a],cp[b],cp[c],y)
        z.update({cp[v]:w[v] for v in range(J.n)})
    deg=Counter(v for *xs,y in J.rows for v in xs)
    for v in range(J.n):
        for _ in range(4-deg[v]):
            p,q=H.var(),H.var()
            # Split the two colors: padding never introduces a mixed block.
            z[p]=w[v]&R; z[q]=w[v]&B
            for cp in copies: H.row(cp[v],p,q)
    assert len({tuple(sorted(row[:3])) for row in H.rows})==len(H.rows)
    assert Counter(v for *xs,y in H.rows for v in xs)==Counter({v:4 for v in range(H.n)})
    return H,z

def mul(a,b):
    return tuple((a[2*i]&b[j])^(a[2*i+1]&b[2+j]) for i in range(2) for j in range(2))
def add(a,b): return tuple(x^y for x,y in zip(a,b))
def det(a): return (a[0]&a[3])^(a[1]&a[2])
def adj(a): return (a[3],a[1],a[2],a[0])
def corr(mask): return (0,mask&1,(mask>>1)&1,0)
@lru_cache(None)
def local(a,b,c,y):
    masks=[a,b,c]
    assert masks[0]^masks[1]^masks[2]==y
    if y: assert all(x in (0,y) for x in masks)
    P,Q,S=map(corr,masks); A,C,E=[add(I,x) for x in (P,Q,S)]
    Y=add(I,corr(y)); Yi=adj(Y)
    for x,t in zip((A,C,E),(P,Q,S)): assert det(x)^det(t)==1
    assert add(mul(A,C),mul(P,Q))==mul(Y,adj(E))
    assert add(mul(C,E),mul(Q,S))==mul(adj(A),Y)
    assert add(mul(mul(E,Yi),A),mul(mul(S,Yi),P))==adj(C)
    if 3 not in masks: assert mul(mul(A,C),E)==Y
    U,V,W=[I if t==3 else add(I,corr(t)) for t in masks]
    assert all(det(x)==1 for x in (U,V,W))
    return mul(mul(U,V),W)!=Y

def check(H,z,conflicts):
    assert len(z)==H.n and sum(x==3 for x in z.values())==conflicts
    assert any(z.values()) # rank 2 together with d_0=1, b_0=0
    for a,b,c,y in H.rows: local(z[a],z[b],z[c],y)

def violations(H,z):
    # Replace the singular I+R+B blocks by I.
    return sum(local(z[i],z[j],z[k],y) for i,j,k,y in H.rows)

def gauss_feasible(cols,x,rhs):
    s=0
    for i,a in enumerate(cols):
        if x>>i&1: s^=a
    return s==rhs

def all_supports(a,u): return [x for x in range(1<<len(a)) if gauss_feasible(a,x,u)]
def brute(a,b,u,v,restricted=None):
    if restricted is None: restricted=(1<<len(a))-1
    return any(not (x&y&restricted) for x in all_supports(a,u) for y in all_supports(b,v))
def quotient(a,b):
    cls=defaultdict(list)
    for i,p in enumerate(zip(a,b)): cls[p].append(i)
    a2=[];b2=[];r=0
    for (x,y),inds in cls.items():
        if len(inds)==1:r|=1<<len(a2)
        a2.append(x);b2.append(y)
    return a2,b2,r

def main():
    patterns=list(product((1,-1),(2,-2),(3,-3)))
    yes=no=total=0; max_n=0; vcounts=Counter()
    for mask in range(256):
        phi=[c for i,c in enumerate(patterns) if mask>>i&1]
        good=next((x for x in product((0,1),repeat=3) if sat(phi,x)),None)
        psi,n=switch(phi,3)
        zero=(0,)*n
        assert sum(not any(true_lit(l,zero) for l in c) for c in psi)==1
        # Exhaustive Boolean check of the switch reduction on all small formulas.
        found=next((x for x in product((0,1),repeat=n) if sat(psi,x)),None)
        assert (good is not None)==(found is not None)
        H,z=base(psi,n,zero,True); check(H,z,1)
        J,w=split(H,z); check(J,w,1)
        L,w=pad(J,w); check(L,w,4)
        bad=violations(L,w); assert 0<bad<=16
        vcounts[bad]+=1; total+=len(L.rows); max_n=max(max_n,L.n)
        if found is None: no+=1
        else:
            yes+=1
            H1,z1=base(psi,n,found,False); J1,z1=split(H1,z1); L1,z1=pad(J1,z1)
            assert L1.rows==L.rows
            check(L1,z1,0); assert violations(L1,z1)==0
    rng=Random(20261211); tested=0
    for _ in range(1200):
        n=rng.randrange(1,8)
        # Few possible column patterns ensure repeated columns are common.
        a=[rng.randrange(4) for _ in range(n)]; b=[rng.randrange(4) for _ in range(n)]
        u,v=rng.randrange(4),rng.randrange(4)
        aa,bb,r=quotient(a,b)
        assert brute(a,b,u,v)==brute(aa,bb,u,v,r)
        tested+=1
    print(f'{yes+no} switch formulas: {yes} SAT, {no} UNSAT; all agree with original SAT.')
    print('All supplied certificates: 1 conflict before and after splitting, 4 after regularization.')
    print(f'{total} regularized triples checked on supplied certificates; max n={max_n}.')
    print(f'Approximate group witnesses: violations histogram {dict(vcounts)}.')
    print('All SAT witnesses checked, including all 15 local identities.')
    print(f'{tested} random small affine-system quotient equivalences checked by enumeration.')

if __name__=='__main__': main()
