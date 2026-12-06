"""Counterfeiter's problem: given the public curriculum (3-set lessons on n ports) and the public state all-ones,
find a lived order reaching it = an exact cover. Issuer plants a cover; decoys make every port lie in exactly d lessons
(no degree leak). Solve with CaDiCaL (exactly-one per port: one at-least-one clause + pairwise at-most-one).
Report median conflicts and seconds vs n; a run is censored at the time limit."""
import random, sys, time, statistics as st
from pysat.solvers import Cadical153
from threading import Timer
def gen(n, d, rng):
    perm=list(range(n)); rng.shuffle(perm)
    plant=[tuple(sorted(perm[i:i+3])) for i in range(0,n,3)]
    for _ in range(1000):
        stubs=[e for e in range(n) for _ in range(d-1)]; rng.shuffle(stubs)
        dec=[tuple(sorted(stubs[i:i+3])) for i in range(0,len(stubs),3)]
        S=set(plant)|set(dec)
        if all(len(set(L))==3 for L in dec) and len(S)==len(plant)+len(dec): break
    else: return None
    L=list(S); rng.shuffle(L); return L
def solve(n, L, limit):
    inc=[[] for _ in range(n)]
    for j,T in enumerate(L):
        for e in T: inc[e].append(j+1)
    s=Cadical153()
    for lst in inc:
        s.add_clause(lst)
        for a in range(len(lst)):
            for b in range(a+1,len(lst)): s.add_clause([-lst[a],-lst[b]])
    timer=Timer(limit, lambda: s.interrupt()); timer.daemon=True; timer.start()
    t0=time.time(); r=s.solve_limited(expect_interrupt=True); dt=time.time()-t0; timer.cancel()
    conf=s.accum_stats().get('conflicts',0); s.delete()
    return r, conf, dt
if __name__=="__main__":
    d=int(sys.argv[1]); ns=[int(x) for x in sys.argv[2].split(",")]; limit=float(sys.argv[3]); reps=int(sys.argv[4])
    rng=random.Random(11)
    for n in ns:
        confs=[]; ts=[]; cens=0
        for _ in range(reps):
            L=gen(n,d,rng)
            if L is None: continue
            r,c,dt=solve(n,L,limit)
            if r is None: cens+=1
            confs.append(c); ts.append(dt)
        print(f"d={d} n={n:5d} lessons={len(L):5d} median conflicts {st.median(confs):10.0f} median s {st.median(ts):7.2f} max s {max(ts):7.2f} censored {cens}/{reps}",flush=True)
