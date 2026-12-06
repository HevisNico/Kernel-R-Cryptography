import random, itertools
def inst(n,c,seed):
    """Unplanted curriculum: k=round(c*n) distinct uniform 3-subsets of [n]."""
    r=random.Random(f"B1-{n}-{c}-{seed}"); L=set(); k=int(round(c*n))
    while len(L)<k: L.add(tuple(sorted(r.sample(range(n),3))))
    return sorted(L)
def two_core(n,L):
    """Iteratively drop lessons containing a port of degree<2 (such a port can never be in a switch)."""
    alive=set(range(len(L)))
    while True:
        deg=[0]*n
        for i in alive:
            for p in L[i]: deg[p]+=1
        dead={i for i in alive if any(deg[p]<2 for p in L[i])}
        if not dead: return sorted(alive)
        alive-=dead
def verify(L,A,B):
    """A,B lists of lesson indices. Check switch definition."""
    if not A or not B or set(A)&set(B): return False
    ua=[p for i in A for p in L[i]]; ub=[p for i in B for p in L[i]]
    if len(ua)!=len(set(ua)) or len(ub)!=len(set(ub)): return False
    return set(ua)==set(ub)
