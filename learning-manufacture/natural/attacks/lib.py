import random, time, itertools
import numpy as np
def instance(n, k, rng):
    L = list({tuple(sorted(rng.sample(range(n), 3))) for _ in range(k)})
    order = L[:]; rng.shuffle(order); used = set(); P = []
    for T in order:
        if not (set(T) & used): P.append(T); used |= set(T)
    W = sorted(used); inside = [T for T in L if set(T) <= used]
    return W, inside, P, L

class Inst:
    def __init__(s, n, k, seed):
        rng = random.Random(seed)
        s.n, s.k = n, k
        s.W, s.inside, s.P, s.L = instance(n, k, rng)
        s.idx = {e:i for i,e in enumerate(s.W)}
        s.m = len(s.inside); s.w = len(s.W)
        s.les = [tuple(s.idx[e] for e in T) for T in s.inside]
        s.inc = [[] for _ in range(s.w)]
        for j,T in enumerate(s.les):
            for e in T: s.inc[e].append(j)
        Pset = set(s.P)
        s.isP = np.array([T in Pset for T in s.inside])

def propagate(w, les, inc, fixed1=(), fixed0=()):
    """unit propagation on exact cover. returns (alive set, chosen set, covered ports) or None on conflict"""
    alive = set(range(len(les))); chosen=set(); covered=[False]*w
    cnt = [len(inc[p]) for p in range(w)]
    stack1 = list(fixed1); 
    def kill(j):
        if j in alive:
            alive.discard(j)
            for e in les[j]: cnt[e]-=1
    for j in fixed0: kill(j)
    while True:
        while stack1:
            j = stack1.pop()
            if j in chosen: continue
            if j not in alive: return None
            for e in les[j]:
                if covered[e]: return None
            alive.discard(j); chosen.add(j)
            for e in les[j]:
                covered[e]=True
            for e in les[j]:
                for j2 in inc[e]:
                    if j2 in alive: kill(j2)
        found=False
        for p in range(w):
            if not covered[p]:
                if cnt[p]==0: return None
                if cnt[p]==1:
                    j=[x for x in inc[p] if x in alive][0]; stack1.append(j); found=True
        if not found: break
    return alive, chosen, covered

def cnf(inst, alive=None):
    cls=[]
    for lst in inst.inc:
        l=[j+1 for j in lst if alive is None or j in alive]
        cls.append(l)
        for a in range(len(l)):
            for b in range(a+1,len(l)): cls.append([-l[a],-l[b]])
    return cls

def check(inst, sol):
    c=[0]*inst.w
    for j in sol:
        for e in inst.les[j]: c[e]+=1
    return all(x==1 for x in c)
