"""OTM v2: erasure by the learning law, absorption by saturation.
Lines r0,r1. Cells (topological):
 E   : (r0,r1)        th .5     preset 1,1   -> fires on any read
 B   : (r0,r1)        th 1.5    preset C,C   -> fires iff both lines (cap: never records)
 K_bi: (E)            th .5     preset bit   -> every read pulses every key cell; bit 0 is silent and WRITES -> erased to 1
 G_bi: (K_bi, r_b)    th C+.5   preset C,C   -> AND; at cap, so it never records what it saw
 O_bi: (G_bi, B)      th .5     preset C,C   -> exposed output (OR with garble)
Checks, exhaustive over keys and all adversary sequences of subsets of {r0,r1} up to length L:
 (1) exposed ANALOG transcript (margins of O cells, None if unpulsed) depends on at most one key;
 (2) after the first lesson X, the FULL internal state is independent of every key k_c with c not in X (true erasure);
 (3) honest single read {r_b} returns k_b."""
import os
import sys, itertools
sys.path.insert(0, os.path.join(os.environ.get("KERNEL_R", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "kernel-R")), "research/order-necessity"))
from closure import step
n, L, C = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
cells = [([("x",0),("x",1)],0.5), ([("x",0),("x",1)],C+0.5)]
K = {}; G = {}; O = {}
for b in (0,1):
    for i in range(n): K[b,i] = len(cells); cells.append(([("c",0)],0.5))
for b in (0,1):
    for i in range(n): G[b,i] = len(cells); cells.append(([("c",K[b,i]),("x",b),("c",1)],C+0.5))
for b in (0,1):
    for i in range(n): O[b,i] = len(cells); cells.append(([("c",G[b,i]),("c",1)],0.5))
offs=[]; idx=0
for p,_ in cells: offs.append(idx); idx+=len(p)
def init(k):
    g=[1,1, C,C]
    for b in (0,1):
        for i in range(n): g.append(k[b][i])
    g += [C,C,C]*(2*n) + [C,C]*(2*n)
    return tuple(g)
def margins(g, X, fired):
    out=[]
    for b in (0,1):
        for i in range(n):
            c=O[b,i]; ports,th=cells[c]; s=None
            pul=[k for k,(t,j) in enumerate(ports) if (t=="x" and j in X) or (t=="c" and fired[j])]
            if pul: s=sum(g[offs[c]+k] for k in pul)-th
            out.append(s)
    return tuple(out)
keys=list(itertools.product([0,1],repeat=n)); KP=[(a,b) for a in keys for b in keys]
subsets=[frozenset([0]),frozenset([1]),frozenset([0,1])]
leak=0; erase_bad=0; honest=True
for l in range(1,L+1):
    for seq in itertools.product(subsets,repeat=l):
        T={}; first={}
        for k in KP:
            g=init(k); tr=[]
            for t,X in enumerate(seq):
                g0=g; g,_,f=step(cells,g,X,C); tr.append(margins(g0,X,f))
                if t==0: first[k]=g
            T[k]=tuple(tr)
        d0=any(T[(a,c)]!=T[(b,c)] for a in keys for b in keys for c in keys)
        d1=any(T[(c,a)]!=T[(c,b)] for a in keys for b in keys for c in keys)
        leak+= d0 and d1
        if l==1:
            X=seq[0]
            for c in (0,1):
                if c in X: continue
                for k in KP:
                    for kk in keys:
                        k2=list(k); k2[c]=kk; k2=tuple(k2)
                        if first[k]!=first[k2]: erase_bad+=1
            if len(X)==1:
                b=min(X)
                honest &= all(tuple(1 if m is not None and m>=0 else 0 for m in T[k][0][b*n:(b+1)*n])==k[b] for k in KP)
print(f"n={n} L={L} C={C}: analog-interface sequences leaking both keys: {leak}; erasure failures after first read: {erase_bad}; honest read ok: {honest}")
