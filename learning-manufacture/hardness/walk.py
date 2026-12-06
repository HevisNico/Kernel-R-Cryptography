"""Kill test 1: WalkSAT-style local search for exact cover on planted regular instances.
State: chosen triples. cover[e] = number of chosen triples containing e. Cost = sum |cover-1|.
Step: pick a random violated port; among its d triples, flip (toggle) the one with best cost delta (prob 1-p), else random."""
import sys, random, time, statistics as st
from planted import gen
def walk(n, L, steps, p, rng):
    inc=[[] for _ in range(n)]
    for j,T in enumerate(L):
        for e in T: inc[e].append(j)
    chosen=[False]*len(L); cover=[0]*n
    viol=set(range(n))
    def delta(j):
        s=-1 if chosen[j] else 1; dlt=0
        for e in L[j]:
            dlt+=abs(cover[e]+s-1)-abs(cover[e]-1)
        return dlt
    for t in range(steps):
        if not viol: return t
        e=rng.choice(tuple(viol)) if len(viol)<64 else rng.sample(sorted(viol),1)[0]
        cand=inc[e]
        if rng.random()<p: j=rng.choice(cand)
        else:
            ds=[(delta(j),rng.random(),j) for j in cand]; j=min(ds)[2]
        s=-1 if chosen[j] else 1; chosen[j]=not chosen[j]
        for x in L[j]:
            cover[x]+=s
            if cover[x]==1: viol.discard(x)
            else: viol.add(x)
    return None
d=int(sys.argv[1]); ns=[int(x) for x in sys.argv[2].split(",")]; reps=int(sys.argv[3]); steps=int(sys.argv[4]); p=float(sys.argv[5])
rng=random.Random(5)
for n in ns:
    res=[]; fails=0; ts=[]
    for _ in range(reps):
        L=gen(n,d,rng); t0=time.time(); r=walk(n,L,steps,p,rng); ts.append(time.time()-t0)
        if r is None: fails+=1
        else: res.append(r)
    print(f"WALK d={d} n={n:5d} p={p}: solved {reps-fails}/{reps}, median steps {st.median(res) if res else '-'} , median s {st.median(ts):.1f}",flush=True)
