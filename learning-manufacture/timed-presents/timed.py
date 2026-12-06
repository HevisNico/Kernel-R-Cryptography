"""Timed test of the spike-level one-time memory with a present proper to each cell.
Discrete ticks. Each tick the adversary forces a subset of sources {E,s0,s1,Bf} or waits. Key cell K_b:
 - outside its present: admitted dose s = sum of gains of pulsed ports arrives at once: V += s.
   V >= th -> spike (observed), enter present; else if pulsed: silent, write +1 on pulsed ports (cap C).
 - inside its present: input not admitted (decoupled); V decays by d per tick.
 - outside the present V also decays by d per tick (sub-threshold leak), floor 0.
Present end rules:
 'recover' : present lasts until V reaches 0 (length depends on the residue)
 'fixed'   : present lasts exactly D ticks, then V is whatever it decayed to
Observation: spike/no spike/unpulsed of both key cells every tick (exact spike timing).
One-time condition checked exhaustively over adaptive strategies (memoised, cycles treated as explored)."""
import itertools, sys
from functools import lru_cache
sys.setrecursionlimit(100000)
C,base,G,Gb,th = 3,1,2,3,4          # displacement design (other key kept as 2 vs 3)
if len(sys.argv) > 4: C,base,G,Gb,th = [int(x) for x in sys.argv[4].split(",")]
rule, d, D = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
KEYS=[(0,0),(0,1),(1,0),(1,1)]
ACTS=[frozenset()]+[frozenset(c) for r in range(1,5) for c in itertools.combinations(["E","s0","s1","Bf"],r)]
def tick(st, F):
    # st: per cell (gk, ga, gg, V, timer)
    B = "Bf" in F or ("s0" in F and "s1" in F)
    out=[]; resp=[]
    for b,(gk,ga,gg,V,tm) in enumerate(st):
        if tm > 0:   # inside its present
            V = max(0, V-d); tm -= 1
            if rule == "recover": tm = 1 if V > 0 else 0
            resp.append("R"); out.append((gk,ga,gg,V,tm)); continue
        pul=[]
        if "E" in F: pul.append(0)
        if ("s%d"%b) in F: pul.append(1)
        if B: pul.append(2)
        g=[gk,ga,gg]
        if not pul:
            V=max(0,V-d); resp.append(None); out.append((gk,ga,gg,V,0)); continue
        V += sum(g[i] for i in pul)
        if V >= th:
            resp.append(1); tm = D if rule=="fixed" else 1
            out.append((gk,ga,gg,V,tm)); continue
        resp.append(0)
        for i in pul:
            if g[i] < C: g[i] += 1
        V=max(0,V-d)
        out.append((g[0],g[1],g[2],V,0))
    return tuple(resp), tuple(out)
def init(k): return tuple((base+k[b],G,Gb,0,0) for b in (0,1))
# observation of the spike only: hide internal 'R' marker (being in present is not observable) -> map R to None
def obsv(r): return tuple(None if x=="R" else x for x in r)
inprog=set()
@lru_cache(None)
def rec(ks, sts, rev):
    key=(ks,sts,rev)
    if key in inprog: return True
    inprog.add(key)
    try:
        for F in ACTS:
            res=[tick(s,F) for s in sts]; resp=[obsv(r) for r,_ in res]; new=[g for _,g in res]
            fun=lambda b: all(len({r for k,r in zip(ks,resp) if k[b]==v})<=1 for v in (0,1))
            groups={}
            for k,r,g in zip(ks,resp,new): groups.setdefault(r,[]).append((k,g))
            if len(groups)>1:
                if rev is None:
                    cands=[b for b in (0,1) if fun(b)]
                    if not cands: return False
                elif not fun(rev): return False
                else: cands=[rev]
            else: cands=[rev]
            if len(groups)==1 and all(x==y for x,y in zip(sts,new)): continue
            for r,items in groups.items():
                if not any(rec(tuple(k for k,_ in items),tuple(g for _,g in items),c) for c in cands): return False
        return True
    finally:
        inprog.discard(key)
hon=all(obsv(tick(init(k),frozenset(["E","s%d"%b]))[0])[b]==k[b] for k in KEYS for b in (0,1))
print(f"design {(C,base,G,Gb,th)} rule={rule} d={d} D={D}: honest={hon} one-time={rec(tuple(KEYS),tuple(init(k) for k in KEYS),None)}")
