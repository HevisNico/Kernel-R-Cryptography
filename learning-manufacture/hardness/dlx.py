"""Specialised attack: Knuth's Algorithm X (exact cover, MRV column choice), counting search nodes, with a node budget.
Exact undo: every (column, row) removal is logged and restored in reverse."""
import sys, random, time, statistics as st
from planted import gen
def algx(n, L, budget):
    cols={e:set() for e in range(n)}
    for j,T in enumerate(L):
        for e in T: cols[e].add(j)
    nodes=[0]
    def search():
        if not cols: return True
        nodes[0]+=1
        if nodes[0]>budget: raise TimeoutError
        c=min(cols, key=lambda k: len(cols[k]))
        if not cols[c]: return False
        for r in list(cols[c]):
            log=[]; popped=[]
            for e in L[r]:
                for r2 in list(cols[e]):
                    for e2 in L[r2]:
                        if e2!=e and e2 in cols and r2 in cols[e2]:
                            cols[e2].discard(r2); log.append((e2,r2))
            for e in L[r]: popped.append((e, cols.pop(e)))
            if search(): return True
            for e,s in reversed(popped): cols[e]=s
            for e2,r2 in reversed(log): cols[e2].add(r2)
        return False
    try: ok=search()
    except TimeoutError: ok=None
    return ok, nodes[0]
if __name__=="__main__":
    d=int(sys.argv[1]); ns=[int(x) for x in sys.argv[2].split(",")]; reps=int(sys.argv[3]); budget=int(sys.argv[4])
    rng=random.Random(11)
    for n in ns:
        res=[]; cens=0; ts=[]
        for _ in range(reps):
            L=gen(n,d,rng); t0=time.time(); ok,nd=algx(n,L,budget); ts.append(time.time()-t0)
            res.append(nd); cens+= ok is None
            if ok is False: print("WARN: no cover found but one is planted", flush=True)
        print(f"DLX d={d} n={n:4d} median nodes {st.median(res):10.0f} median s {st.median(ts):6.2f} censored {cens}/{reps}",flush=True)
