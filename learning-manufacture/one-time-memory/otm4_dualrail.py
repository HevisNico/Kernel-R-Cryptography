"""OTM v4 = v3 with dual-rail storage: each key bit stored as two K cells (bit, not bit); the output gate reads the 'bit' rail.
Extra check: the NUMBER of writes during every lesson (global power proxy) is independent of both keys."""
import os
import sys, itertools
sys.path.insert(0, os.path.join(os.environ.get("KERNEL_R", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "kernel-R")), "research/order-necessity"))
from closure import step
n, L, C = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
cells = [([("x",0),("x",1)],0.5), ([("x",0),("x",1)],C+0.5)]
K = {}; G = {}; O = {}
for b in (0,1):
    for i in range(n):
        for r in (0,1): K[b,i,r] = len(cells); cells.append(([("c",0)],0.5))
for b in (0,1):
    for i in range(n): G[b,i] = len(cells); cells.append(([("c",K[b,i,0]),("x",b),("c",1)],C+0.5))
for b in (0,1):
    for i in range(n): O[b,i] = len(cells); cells.append(([("c",G[b,i]),("c",1)],0.5))
offs=[]; idx=0
for p,_ in cells: offs.append(idx); idx+=len(p)
def init(k):
    g=[1,1,C,C]
    for b in (0,1):
        for i in range(n): g += [k[b][i], 1-k[b][i]]
    return tuple(g + [C,C,C]*(2*n) + [C,C]*(2*n))
def margins(g, X, fired):
    out=[]
    for b in (0,1):
        for i in range(n):
            c=O[b,i]; ports,th=cells[c]
            pul=[k for k,(t,j) in enumerate(ports) if (t=="x" and j in X) or (t=="c" and fired[j])]
            out.append(sum(g[offs[c]+k] for k in pul)-th if pul else None)
    return tuple(out)
keys=list(itertools.product([0,1],repeat=n)); KP=[(a,b) for a in keys for b in keys]
subsets=[frozenset([0]),frozenset([1]),frozenset([0,1])]
leak=0; erase_bad=0; honest=True; power_bad=0
for l in range(1,L+1):
    for seq in itertools.product(subsets,repeat=l):
        T={}; first={}; P={}
        for k in KP:
            g=init(k); tr=[]; pw=[]
            for t,X in enumerate(seq):
                g0=g; g,_,f=step(cells,g,X,C); tr.append(margins(g0,X,f)); pw.append(sum(1 for a,b2 in zip(g0,g) if a!=b2))
                if t==0: first[k]=g
            T[k]=tuple(tr); P[k]=tuple(pw)
        leak += any(T[(a,c)]!=T[(b,c)] for a in keys for b in keys for c in keys) and any(T[(c,a)]!=T[(c,b)] for a in keys for b in keys for c in keys)
        power_bad += len(set(P.values()))>1
        if l==1:
            X=seq[0]
            for c in (0,1):
                if c in X: continue
                for k in KP:
                    for kk in keys:
                        k2=list(k); k2[c]=kk
                        if first[k]!=first[tuple(k2)]: erase_bad+=1
            if len(X)==1:
                b=min(X); honest &= all(tuple(1 if m is not None and m>=0 else 0 for m in T[k][0][b*n:(b+1)*n])==k[b] for k in KP)
print(f"dual-rail n={n} L={L} C={C}: analog leaks {leak}; erasure failures {erase_bad}; honest ok {honest}; sequences where write COUNT depends on keys: {power_bad}")
