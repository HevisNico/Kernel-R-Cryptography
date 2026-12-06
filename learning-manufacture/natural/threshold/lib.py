import random, time, sys
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from pysat.solvers import Cadical153
from threading import Timer
def instance(n, k, rng):
    L = list({tuple(sorted(rng.sample(range(n), 3))) for _ in range(k)})
    order = L[:]; rng.shuffle(order); used = set(); P = []
    for T in order:
        if not (set(T) & used): P.append(T); used |= set(T)
    W = sorted(used); inside = [T for T in L if set(T) <= used]
    return W, inside, P
def solve(W, inside, limit_conf, tlim):
    idx = {e:i for i,e in enumerate(W)}; inc = [[] for _ in W]
    for j,T in enumerate(inside):
        for e in T: inc[idx[e]].append(j+1)
    s = Cadical153()
    for lst in inc:
        s.add_clause(lst)
        for a in range(len(lst)):
            for b in range(a+1,len(lst)): s.add_clause([-lst[a],-lst[b]])
    s.conf_budget(limit_conf)
    tm=Timer(tlim, lambda: s.interrupt()); tm.start()
    t0=time.time(); r=s.solve_limited(expect_interrupt=True); dt=time.time()-t0; tm.cancel()
    c=s.accum_stats().get('conflicts',0); s.delete(); return r,c,dt
def kernel(W, inside):
    ports=set(W); les=[set(T) for T in inside]; alive=set(range(len(les)))
    while True:
        cand={p:[] for p in ports}
        for j in alive:
            for p in les[j]: cand[p].append(j)
        forced=[p for p in ports if len(cand[p])==1]
        if not forced: break
        p=forced[0]; j=cand[p][0]; T=les[j]
        ports-=T
        alive={i for i in alive if not (les[i]&T)}
    # remove lessons not fully inside remaining ports (already ensured), components
    cand={p:[] for p in ports}
    for j in alive:
        for p in les[j]: cand[p].append(j)
    # largest component of kernel hypergraph
    par={p:p for p in ports}
    def f(x):
        while par[x]!=x: par[x]=par[par[x]]; x=par[x]
        return x
    for j in alive:
        a,b,c=list(les[j]); par[f(a)]=f(b); par[f(a)]=f(c)
    from collections import Counter
    comp=Counter(f(p) for p in ports)
    return len(ports), len(alive), (max(comp.values()) if comp else 0)
def count_covers(W, inside, cap=10**6, node_cap=5*10**6):
    idx={e:i for i,e in enumerate(W)}; m=len(W)
    cand=[[] for _ in range(m)]
    Ts=[tuple(idx[e] for e in T) for T in inside]
    for j,T in enumerate(Ts):
        for p in T: cand[p].append(j)
    covered=[False]*m; blocked=[0]*len(Ts)  # number of covered ports in lesson
    cnt=[0]; nodes=[0]
    def rec():
        nodes[0]+=1
        if cnt[0]>=cap or nodes[0]>=node_cap: return
        best=None; bl=None
        for p in range(m):
            if not covered[p]:
                l=[j for j in cand[p] if blocked[j]==0]
                if not l: return
                if best is None or len(l)<len(bl):
                    best=p; bl=l
                    if len(l)==1: break
        if best is None: cnt[0]+=1; return
        for j in bl:
            for p in Ts[j]:
                covered[p]=True
                for i in cand[p]: blocked[i]+=1
            rec()
            for p in Ts[j]:
                covered[p]=False
                for i in cand[p]: blocked[i]-=1
    rec()
    return cnt[0], (cnt[0]>=cap or nodes[0]>=node_cap)
