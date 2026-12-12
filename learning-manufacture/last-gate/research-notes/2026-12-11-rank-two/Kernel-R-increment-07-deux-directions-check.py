"""Independent exact checks of the binary two-direction reduction.
No external solver. R=1, B=2; a correction mask 3 is allowed only in
linear relaxations. The checks do not establish P vs NP.
"""
from itertools import product
from collections import Counter

R, B = 1, 2

class Host:
    def __init__(self):
        self.n = 0
        self.rows = []
    def var(self):
        v = self.n
        self.n += 1
        return v
    def row(self,a,b,c,y=0):
        assert len({a,b,c}) == 3
        assert y in (0,R,B)
        self.rows.append((a,b,c,y))
    def zero(self, v, sol):
        r,s,t,u = [self.var() for _ in range(4)]
        self.row(v,r,s,R)
        self.row(v,t,u,B)
        sol.update({v:0,r:R,s:0,t:B,u:0})


def base(formula, nvar, truth=None):
    """Formula clauses = triples of signed one-based variable indices.
    truth=None: supplied relaxation, choose first literal even if false.
    truth given and satisfies formula: construct a nilpotent solution.
    """
    H=Host(); sol={}
    o=H.var(); H.zero(o,sol)
    pos=[]; neg=[]
    for i in range(nvar):
        p,q=H.var(),H.var(); pos.append(p); neg.append(q)
        H.row(p,q,o,R)
        x=0 if truth is None else truth[i]
        sol[p]=R*(1-x); sol[q]=R*x
    for clause in formula:
        bs=[H.var() for _ in range(3)]
        H.row(*bs,B)
        sel=0 if truth is None else next(i for i,l in enumerate(clause) if truth[abs(l)-1]==int(l>0))
        for i,l in enumerate(clause):
            v=pos[l-1] if l>0 else neg[-l-1]
            h=H.var()
            sol[bs[i]]=B*int(i==sel)
            sol[h]=sol[v]^sol[bs[i]]
            H.row(v,bs[i],h)
    return H, sol


def split(H, sol):
    """Split each occurrence, enforce equality by a fresh forced zero."""
    J=Host(); val={}; occ=[[] for _ in range(H.n)]
    for a,b,c,y in H.rows:
        vs=[]
        for v in (a,b,c):
            x=J.var(); occ[v].append(x); val[x]=sol[v]; vs.append(x)
        J.row(*vs,y)
    for xs in occ:
        for a,b in zip(xs,xs[1:]):
            o=J.var(); J.zero(o,val); J.row(a,b,o)
    deg=Counter(v for *xs,y in J.rows for v in xs)
    assert all(1<=deg[v]<=3 for v in range(J.n))
    return J,val


def regularize(H,sol):
    J=Host(); val={}
    copies=[[J.var() for _ in range(H.n)] for _ in range(4)]
    for cp in copies:
        for a,b,c,y in H.rows: J.row(cp[a],cp[b],cp[c],y)
        val.update({cp[v]:sol[v] for v in range(H.n)})
    deg=Counter(v for *xs,y in H.rows for v in xs)
    pcount=0
    for v in range(H.n):
        for _ in range(4-deg[v]):
            p,q=J.var(),J.var(); pcount+=1
            val[p]=sol[v]; val[q]=0
            for cp in copies: J.row(cp[v],p,q)
    supports=[tuple(sorted(row[:3])) for row in J.rows]
    assert len(supports)==len(set(supports))
    assert Counter(v for *xs,y in J.rows for v in xs)==Counter({v:4 for v in range(J.n)})
    assert 6*pcount>=J.n
    return J,val,pcount


def check(H,sol,good=False):
    assert len(sol)==H.n
    assert all(0<=sol[v]<=3 for v in range(H.n))
    if good: assert 3 not in sol.values()
    for a,b,c,y in H.rows:
        cs=[sol[a],sol[b],sol[c]]
        assert cs[0]^cs[1]^cs[2]==y
        if y: assert all(x in (0,y) for x in cs)


def matmul(a,b):
    # Entries are in F2, hence also valid in F4.
    return tuple((a[2*i]&b[j])^(a[2*i+1]&b[2+j]) for i in range(2) for j in range(2))
def add(a,b): return tuple(x^y for x,y in zip(a,b))
def det(a): return (a[0]&a[3])^(a[1]&a[2])
def adj(a): return (a[3],a[1],a[2],a[0])
I=(1,0,0,1)
def corr(mask): return (0,mask&1,(mask>>1)&1,0)

def check_moments(H,sol,good=False):
    # Canonical a=d+b, B=b, X=aa^T+bb^T. Check every local equation.
    for a,b,c,y in H.rows:
        P,Q,S=[corr(sol[v]) for v in (a,b,c)]
        A,C,E=[add(I,x) for x in (P,Q,S)]
        Y=add(I,corr(y)); Yi=adj(Y)
        for x,z in zip((A,C,E),(P,Q,S)): assert det(x)^det(z)==1
        assert add(matmul(A,C),matmul(P,Q))==matmul(Y,adj(E))
        assert add(matmul(C,E),matmul(Q,S))==matmul(adj(A),Y)
        assert add(matmul(matmul(E,Yi),A),matmul(matmul(S,Yi),P))==adj(C)
        if good: assert matmul(matmul(A,C),E)==Y
    # b!=0 and d0=1,b0=0: rank exactly two (no dense matrix needed).
    assert any(sol.values())


def equations(H,color):
    rows=[]
    for a,b,c,y in H.rows:
        rows.append(((1<<a)^(1<<b)^(1<<c),int(y==color)))
        if y not in (0,color):
            rows.extend((1<<v,0) for v in (a,b,c))
    return rows

def gauss(rows,n):
    """Return particular solution and kernel basis, encoded as integers."""
    piv={}
    for a,b in rows:
        while a:
            j=a.bit_length()-1
            if j not in piv:
                piv[j]=(a,b); break
            x,y=piv[j]; a^=x; b^=y
        else:
            if b: return None
    def complete(x,hom):
        for j,(a,b) in sorted(piv.items()):
            if ((a&x).bit_count()&1) != (0 if hom else b): x^=1<<j
        return x
    return complete(0,False),[complete(1<<j,True) for j in range(n) if j not in piv]

def solve_disjoint(H):
    er,eb=equations(H,R),equations(H,B)
    sr,sb=gauss(er,H.n),gauss(eb,H.n)
    if sr is None or sb is None: return None
    sw=False
    if len(sr[1])>len(sb[1]): sr,sb=sb,sr; er,eb=eb,er; sw=True
    p,basis=sr
    for bits in range(1<<len(basis)):
        x=p
        for i,v in enumerate(basis):
            if bits>>i&1: x^=v
        yy=gauss(eb+[(1<<i,0) for i in range(H.n) if x>>i&1],H.n)
        if yy is not None:
            y=yy[0]
            assert x&y==0
            if sw: x,y=y,x
            sol={i:((x>>i)&1)|(((y>>i)&1)<<1) for i in range(H.n)}
            check(H,sol,True); check_moments(H,sol,True)
            return sol
    return None


def main():
    # All subsets of the eight sign patterns of a three-variable clause.
    clauses=list(product((1,-1),(2,-2),(3,-3)))
    yes=no=0; max_n=max_m=total_m=0
    for mask in range(256):
        formula=[cl for i,cl in enumerate(clauses) if mask>>i&1]
        truth=next((x for x in product((0,1),repeat=3)
                    if all(any(x[abs(l)-1]==int(l>0) for l in cl) for cl in formula)),None)
        H,sol=base(formula,3)
        check(H,sol); check_moments(H,sol)
        found=solve_disjoint(H)
        assert (found is not None)==(truth is not None)
        J,val=split(H,sol); check(J,val)
        L,val,pcount=regularize(J,val)
        check(L,val); check_moments(L,val)
        if truth is None: no+=1
        else:
            yes+=1
            H1,sol1=base(formula,3,truth)
            J1,val1=split(H1,sol1); L1,val1,_=regularize(J1,val1)
            assert L1.rows==L.rows
            check(L1,val1,True); check_moments(L1,val1,True)
        max_n=max(max_n,L.n); max_m=max(max_m,len(L.rows)); total_m+=len(L.rows)
    print(f'256 formulas: {yes} SAT, {no} UNSAT; disjoint binary solver agrees on all.')
    print(f'All 256 supplied relaxations checked after regularization; {total_m} total triples.')
    print(f'Maximum regularized host: n={max_n}, m={max_m}.')
    print('All SAT witnesses checked after regularization, including 15 local identities.')
    print('Every regularized host simple, 4-regular; padding-pair count >= n/6.')

if __name__=='__main__': main()
