# Anchor-trapdoor census for the lossy-curriculum PKE (t=1, cap 1 greedy learner).
# pk = random 3-uniform lessons (density c_r) + planted vertex-disjoint anchors (alpha*n triples).
# Encrypt: random order -> kept packing P, W = union(P). Decrypt: from W (+trapdoor) recover P.
import random, sys
from collections import defaultdict

def instance(n, c_r, alpha, rng):
    L = []
    for _ in range(int(c_r*n)):
        L.append(tuple(sorted(rng.sample(range(n),3))))
    perm = list(range(n)); rng.shuffle(perm)
    A = []
    for i in range(int(alpha*n)):
        A.append(tuple(sorted(perm[3*i:3*i+3])))
    lessons = list(set(L)) ; aset=set(A)
    lessons = [l for l in lessons if l not in aset] + A
    return lessons, aset

def live(lessons, n, rng):
    order = list(range(len(lessons))); rng.shuffle(order)
    g = [0]*n; P=[]
    for i in order:
        l = lessons[i]
        if all(g[p]==0 for p in l):
            for p in l: g[p]=1
            P.append(i)
    return P, g

def peel(lessons, n, W, known):
    # unit propagation: each port of W covered exactly once by lessons inside W
    cand = set(i for i,l in enumerate(lessons) if all(W[p] for p in l))
    byport = defaultdict(set)
    for i in cand:
        for p in lessons[i]: byport[p].add(i)
    chosen=set(); covered=[0]*n
    stack=list(known)
    def take(i):
        if i in chosen: return True
        if any(covered[p] for p in lessons[i]): return False
        chosen.add(i)
        for p in lessons[i]:
            covered[p]=1
            for j in list(byport[p]):
                if j!=i and j in cand:
                    cand.discard(j)
                    for q in lessons[j]:
                        byport[q].discard(j)
        return True
    while True:
        while stack:
            if not take(stack.pop()): return None
        forced=[]
        for p in range(n):
            if W[p] and not covered[p]:
                s = byport[p]
                if len(s)==0: return None
                if len(s)==1: forced.append(next(iter(s)))
        if not forced: break
        stack=forced
    return chosen

def run(n, c_r, alpha, trials, seed):
    rng = random.Random(seed)
    out=defaultdict(float)
    for t in range(trials):
        lessons, A = instance(n,c_r,alpha,rng)
        aidx = set(i for i,l in enumerate(lessons) if l in A)
        P,W = live(lessons,n,rng); Pset=set(P)
        keptA = Pset & aidx
        inW = [i for i in aidx if all(W[p] for p in lessons[i])]
        out['|W|/n'] += sum(W)/n
        out['anchor share of P'] += len(keptA)/len(P)
        out['P(kept | anchor in W)'] += len(keptA)/max(1,len(inW))
        r0 = peel(lessons,n,W,[])             # no trapdoor
        r1 = peel(lessons,n,W,list(keptA))    # oracle: true kept anchors
        full = lambda r: r is not None and set().union(*[set(lessons[i]) for i in r]) == set(p for p in range(n) if W[p]) if r else False
        out['peel success, no trapdoor'] += full(r0)
        out['peel success, oracle kept anchors'] += full(r1)
        out['frac P recovered, oracle'] += (len(r1)/len(P)) if r1 else 0
        # random 40% of P known (recall-threshold check)
        k40 = rng.sample(P, int(0.40*len(P)))
        r2 = peel(lessons,n,W,k40); out['peel success, 40% of P known'] += full(r2)
    for k in out: out[k]/=trials
    return dict(out)

if __name__=='__main__':
    n=int(sys.argv[1]); trials=int(sys.argv[2])
    for c_tot in (3.9, 4.5, 5.0):
        for alpha in (0.0, 0.2, 0.33):
            c_r = c_tot-alpha
            r = run(n,c_r,alpha,trials,seed=1)
            print(f"n={n} c_total={c_tot} alpha={alpha}: " + ", ".join(f"{k}={v:.3f}" for k,v in r.items()), flush=True)
