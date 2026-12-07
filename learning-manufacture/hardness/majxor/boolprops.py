"""Properties of Boolean predicates given as truth tables (bit x of tt = P(x), x_i = bit i of x).
walsh, resilience, algebraic degree, algebraic immunity (exact, GF(2) rank), stiflability."""
import itertools, numpy as np
def tt_list(tt,k): return [(tt>>x)&1 for x in range(1<<k)]
def walsh(f,k):
    N=1<<k; return [sum((-1)**(f[x]^(bin(x&a).count('1')&1)) for x in range(N)) for a in range(N)]
def resilience(f,k):
    W=walsh(f,k)
    if W[0]!=0: return -1
    t=0
    for w in range(1,k+1):
        if all(W[a]==0 for a in range(1<<k) if bin(a).count('1')==w): t=w
        else: break
    return t
def max_corr(f,k,maxw):
    W=walsh(f,k); N=1<<k
    return max(abs(W[a])/N for a in range(N) if 0<bin(a).count('1')<=maxw)
def anf(f,k):
    a=list(f)
    for i in range(k):
        for x in range(1<<k):
            if x>>i&1: a[x]^=a[x^(1<<i)]
    return a
def degree(f,k): a=anf(f,k); return max((bin(x).count('1') for x in range(1<<k) if a[x]),default=-1)
def rank2(rows):
    rows=[int(r) for r in rows]; r=0; piv=[]
    basis=[]
    for v in rows:
        for b in basis: v=min(v,v^b)
        if v: basis.append(v)
    return len(basis)
def annihilator_deg(points,k):
    """min degree d of a nonzero polynomial vanishing on all given points (as a function on the cube
    it must be nonzero somewhere off the set; we require nonzero polynomial in multilinear basis,
    i.e. nonzero function since multilinear rep is unique)."""
    for d in range(0,k+1):
        mons=[m for m in range(1<<k) if bin(m).count('1')<=d]
        # matrix: rows = points, cols = monomials; kernel nonzero iff rank < #mons
        rows=[]
        for x in points:
            v=0
            for c,m in enumerate(mons):
                if x&m==m: v|=1<<c
            rows.append(v)
        if rank2(rows)<len(mons): return d
    return k+1
def immunity(f,k):
    """AR immunity of constraints P=0 and P=1: min degree of nonzero g vanishing on P^{-1}(b)."""
    return tuple(annihilator_deg([x for x in range(1<<k) if f[x]==b],k) for b in (0,1))
def stifle_level(f,k):
    """largest s such that for every s-set B of free positions and each b, some fixing of the
    other k-s positions makes P constant b."""
    best=0
    for s in range(1,k):
        ok=True
        for B in itertools.combinations(range(k),s):
            O=[i for i in range(k) if i not in B]
            for b in (0,1):
                found=False
                for a in range(1<<len(O)):
                    if all(f[x]==b for x in range(1<<k) if all(((x>>O[r])&1)==((a>>r)&1) for r in range(len(O)))):
                        found=True;break
                if not found: ok=False;break
            if not ok: break
        if ok: best=s
        else: break
    return best
