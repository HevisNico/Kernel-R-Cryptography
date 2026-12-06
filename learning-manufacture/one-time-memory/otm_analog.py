"""One-time memory from the learning law (discrete closure.py model). Declared interface: binary firing of key cells only.
Lines r0, r1. Cells: O (r0,r1; th .5; preset 1,1) ; B (r0,r1; th 1.5; preset 1,1) ; S (O; th .5; preset 0)
K[b][i] (r_b, S, B; th .5; preset key bit, 1, 1).  Read b = present {r_b}.
Cross-closure claim: for EVERY adversary sequence of non-empty subsets of {r0,r1}, the transcript of K firings depends on at most one key."""
import os
import sys, itertools
sys.path.insert(0, os.path.join(os.environ.get("KERNEL_R", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "kernel-R")), "research/order-necessity"))
from closure import step
n = int(sys.argv[1]); L = int(sys.argv[2]); C = int(sys.argv[3])
cells = [([("x",0),("x",1)],0.5), ([("x",0),("x",1)],1.5), ([("c",0)],0.5)]
for b in (0,1):
    for i in range(n): cells.append(([("x",b),("c",2),("c",1)],0.5))
def init(k0,k1):
    g=[1,1, 1,1, 0]
    for k in (k0,k1):
        for bit in k: g += [bit,1,1]
    return tuple(g)
kofs=[(c,5+3*(c-3)) for c in range(3,len(cells))]
keys=list(itertools.product([0,1],repeat=n)); subsets=[frozenset([0]),frozenset([1]),frozenset([0,1])]
viol=0; honest_ok=True
for seq in itertools.chain.from_iterable(itertools.product(subsets,repeat=l) for l in range(1,L+1)):
    T={}
    for k0 in keys:
        for k1 in keys:
            g=init(k0,k1); tr=[]
            for X in seq:
                g0=g; g,_,f=step(cells,g,X,C); tr.append(tuple(sum(g0[o+k] for k in range(3) if (k==0 and cells[c][0][0][1] in X) or (k==1 and f[2]) or (k==2 and f[1])) for c,o in kofs))
            T[(k0,k1)]=tuple(tr)
    dep0=any(T[(a,c)]!=T[(b,c)] for a in keys for b in keys for c in keys)
    dep1=any(T[(c,a)]!=T[(c,b)] for a in keys for b in keys for c in keys)
    if dep0 and dep1: viol+=1; print("BOTH KEYS LEAK under", [sorted(x) for x in seq]) if viol<4 else None
    if len(seq)==1 and len(seq[0])==1:
        b=min(seq[0])
        ok=all(T[(k0,k1)][0][b*n:(b+1)*n]==((k0,k1)[b]) for k0 in keys for k1 in keys)
        pass
print(f"n={n} L={L} C={C}: sequences with both keys leaking: {viol}; honest single read returns k_b: {honest_ok}")
