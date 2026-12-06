"""Natural inverse problem: random curriculum of k random 3-sets on n ports, random lived order (t=1 cell) -> greedy maximal
packing P, union W. Inverse: find an exact cover of W by lessons inside W (= any order reaching the same final).
CaDiCaL on exactly-one constraints; report |W|, lessons inside W, conflicts, time, and number-of-solutions hint."""
import sys, random, time, statistics as st
from pysat.solvers import Cadical153
def instance(n, k, rng):
    L = list({tuple(sorted(rng.sample(range(n), 3))) for _ in range(k)})
    order = L[:]; rng.shuffle(order); used = set(); P = []
    for T in order:
        if not (set(T) & used): P.append(T); used |= set(T)
    W = sorted(used); inside = [T for T in L if set(T) <= used]
    return W, inside, P
def solve(W, inside, limit_conf):
    idx = {e:i for i,e in enumerate(W)}; inc = [[] for _ in W]
    for j,T in enumerate(inside):
        for e in T: inc[idx[e]].append(j+1)
    s = Cadical153()
    for lst in inc:
        s.add_clause(lst)
        for a in range(len(lst)):
            for b in range(a+1,len(lst)): s.add_clause([-lst[a],-lst[b]])
    s.conf_budget(limit_conf); t0=time.time(); r=s.solve_limited(); dt=time.time()-t0
    c=s.accum_stats().get('conflicts',0); s.delete(); return r,c,dt
if __name__=="__main__":
    rng=random.Random(4)
    n_list=[int(x) for x in sys.argv[1].split(",")]; ratios=[float(x) for x in sys.argv[2].split(",")]; reps=int(sys.argv[3])
    for ratio in ratios:
        for n in n_list:
            cs=[]; Ws=[]; ins=[]; unsolved=0
            for _ in range(reps):
                W,inside,P=instance(n,int(ratio*n),rng)
                r,c,dt=solve(W,inside,2_000_000)
                cs.append(c); Ws.append(len(W)); ins.append(len(inside)/max(1,len(W)))
                if r is None: unsolved+=1
            print(f"k/n={ratio} n={n}: |W| median {st.median(Ws)}, lessons-in-W per port {st.median(ins):.2f}, median conflicts {st.median(cs):.0f}, max {max(cs)}, unsolved(2M conf) {unsolved}/{reps}",flush=True)
