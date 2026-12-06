import sys, json, time, threading, random
import numpy as np
from lib import *
from bp import BP
from feat import features
from pysat.solvers import Cadical153

def cad(I, budget, tlim, phases=None):
    s=Cadical153(bootstrap_with=cnf(I))
    if phases is not None: s.set_phases(phases)
    s.conf_budget(budget)
    t=threading.Timer(tlim, s.interrupt); t.start()
    t0=time.time(); r=s.solve_limited(expect_interrupt=True); dt=time.time()-t0; t.cancel()
    c=s.accum_stats().get('conflicts',0)
    ok=None
    if r: 
        mdl=s.get_model(); sol=[v-1 for v in mdl if v>0]; ok=check(I,sol)
    s.delete(); return dict(solved=bool(r), conflicts=c, time=round(dt,2), valid=ok)

def bp_lmarg(I):
    B=BP(I.les,I.w); lm,_=B.run(np.ones(I.m,bool),None,iters=500); return lm

def phases_from(score, I):
    # top w/3 lessons -> positive phase
    order=np.argsort(-score); pos=set(order[:I.w//3].tolist())
    return [ (j+1) if j in pos else -(j+1) for j in range(I.m)]

def milp(I, c, tlim):
    from scipy.optimize import milp as M, LinearConstraint, Bounds
    from scipy.sparse import lil_matrix
    A=lil_matrix((I.w,I.m))
    for j,T in enumerate(I.les):
        for e in T: A[e,j]=1
    t0=time.time()
    r=M(c, constraints=LinearConstraint(A.tocsr(),1,1), integrality=np.ones(I.m), bounds=Bounds(0,1), options=dict(time_limit=tlim, disp=False, mip_rel_gap=1e9))
    dt=time.time()-t0
    ok=None; solved=r.x is not None and r.status in (0,1) and r.x is not None
    if r.x is not None:
        sol=[j for j in range(I.m) if r.x[j]>0.5]; ok=check(I,sol); solved=ok
    return dict(solved=bool(solved), status=int(r.status), nodes=int(getattr(r,'mip_node_count',-1) or -1), time=round(dt,2), valid=ok)

def lp_integral(I):
    from scipy.optimize import linprog
    from scipy.sparse import lil_matrix
    A=lil_matrix((I.w,I.m))
    for j,T in enumerate(I.les):
        for e in T: A[e,j]=1
    rng=np.random.default_rng(0)
    r=linprog(rng.random(I.m),A_eq=A.tocsr(),b_eq=np.ones(I.w),bounds=(0,1),method='highs')
    x=r.x; frac=int(np.sum((x>1e-6)&(x<1-1e-6)))
    return frac

def dpll_bp(I, tlim, use_bp=True, score=None):
    """DPLL branching on most constrained port; candidates ordered by BP marginal (recomputed at each node) or static score"""
    B=BP(I.les,I.w); t0=time.time(); nodes=[0]
    les=I.les; inc=I.inc
    class TO(Exception): pass
    def rec(f1,f0):
        if time.time()-t0>tlim: raise TO
        nodes[0]+=1
        pr=propagate(I.w,les,inc,f1,f0)
        if pr is None: return None
        alive,chosen,cov=pr
        unc=[p for p in range(I.w) if not cov[p]]
        if not unc: return chosen
        p=min(unc,key=lambda p: sum(1 for j in inc[p] if j in alive))
        cands=[j for j in inc[p] if j in alive]
        if use_bp:
            am=np.zeros(I.m,bool); am[list(alive)]=True
            lm,_=B.run(am,None,iters=100)
            cands.sort(key=lambda j:-lm[j])
        else:
            cands.sort(key=lambda j:-score[j])
        f0n=list(f0)
        for j in cands:
            res=rec(list(chosen)+[j],f0n)
            if res is not None: return res
            f0n=f0n+[j]
        return None
    try:
        sol=rec([],[])
        return dict(solved=sol is not None, nodes=nodes[0], time=round(time.time()-t0,2), valid=check(I,sol) if sol else None)
    except TO:
        return dict(solved=False, nodes=nodes[0], time=round(time.time()-t0,2))
    except RecursionError:
        return dict(solved=False, nodes=nodes[0], err='rec')

def bp_decimate(I, tries=5, seed=0):
    """BP-guided decimation, no backtracking: fix top-marginal lesson, propagate, repeat"""
    B=BP(I.les,I.w); rng=np.random.default_rng(seed); succ=0; t0=time.time()
    for t in range(tries):
        f1=[];f0=[]
        while True:
            pr=propagate(I.w,I.les,I.inc,f1,f0)
            if pr is None: break
            alive,chosen,cov=pr
            if all(cov): succ+=1; break
            am=np.zeros(I.m,bool); am[list(alive)]=True
            lm,_=B.run(am,None,iters=200,rng=rng if t>0 else None)
            j=int(np.argmax(lm)); f1=list(chosen)+[j]
    return dict(succ=succ, tries=tries, time=round(time.time()-t0,2))

def walk(I, tlim, noise=0.2, seed=0):
    """packing local search: pick uncovered port, insert a lesson covering it, kick out overlapping lessons."""
    rng=random.Random(seed); les=I.les; inc=I.inc
    owner=[-1]*I.w; sel=set(); unc=set(range(I.w)); t0=time.time(); steps=0; best=I.w
    tabu={}
    while unc:
        steps+=1
        if steps%2000==0 and time.time()-t0>tlim: break
        p=rng.choice(tuple(unc)) if steps%50==0 or len(unc)<64 else next(iter(unc))
        cands=inc[p]
        if rng.random()<noise: j=rng.choice(cands)
        else:
            bestd=None
            for j2 in cands:
                if tabu.get(j2,-1)>steps: continue
                kick=set(owner[e] for e in les[j2] if owner[e]>=0)
                d=sum(3 for _ in kick)-3   # ports uncovered by removal minus newly covered... approx
                d=3*len(kick)-3
                if bestd is None or d<bestd or (d==bestd and rng.random()<0.5): bestd=d; j=j2
            if bestd is None: j=rng.choice(cands)
        for e in les[j]:
            o=owner[e]
            if o>=0:
                sel.discard(o); tabu[o]=steps+5
                for e2 in les[o]: owner[e2]=-1; unc.add(e2)
        sel.add(j)
        for e in les[j]: owner[e]=j; unc.discard(e)
        best=min(best,len(unc))
    return dict(solved=not unc, steps=steps, time=round(time.time()-t0,2), best_uncovered=best, valid=check(I,sel) if not unc else None)

def kernel(I, probe_tlim=30):
    pr=propagate(I.w,I.les,I.inc)
    alive,chosen,cov=pr
    # failed-literal probing to fixpoint
    f1=list(chosen); f0=[]; t0=time.time(); changed=True
    while changed and time.time()-t0<probe_tlim:
        changed=False
        for j in sorted(alive):
            if j in f0: continue
            if propagate(I.w,I.les,I.inc,f1+[j],f0) is None:
                f0.append(j); changed=True
        pr=propagate(I.w,I.les,I.inc,f1,f0); alive,chosen,cov=pr; f1=list(chosen)
    # components of residual hypergraph
    unc=[p for p in range(I.w) if not cov[p]]
    par=list(range(I.w))
    def fd(x):
        while par[x]!=x: par[x]=par[par[x]]; x=par[x]
        return x
    for j in alive:
        a,b,c=I.les[j]; par[fd(a)]=fd(b); par[fd(c)]=fd(b)
    comps={}
    for p in unc: comps.setdefault(fd(p),0); comps[fd(p)]+=1
    return dict(fixed_by_up=len(propagate(I.w,I.les,I.inc)[1]), alive_after_probe=len(alive), ports_left=len(unc), removed_by_probe=len(f0),
                comps=sorted(comps.values(),reverse=True)[:3])

if __name__=="__main__":
    ratio,n,s,meth=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4]
    T=float(sys.argv[5]) if len(sys.argv)>5 else 60
    I=Inst(n,ratio*n,1000*ratio+10*n+s)
    out=dict(ratio=ratio,n=n,s=s,meth=meth,w=I.w,m=I.m)
    if meth=='cad': out.update(cad(I,2_000_000,T))
    elif meth=='cad_bp': out.update(cad(I,2_000_000,T,phases_from(bp_lmarg(I),I)))
    elif meth=='cad_feat': out.update(cad(I,2_000_000,T,phases_from(features(I)['sum 1/degW'],I)))
    elif meth=='cad_P':  # oracle phase = planted P (upper bound on what phase can do)
        out.update(cad(I,2_000_000,T,[(j+1) if I.isP[j] else -(j+1) for j in range(I.m)]))
    elif meth=='milp_feas': out.update(milp(I,np.zeros(I.m),T))
    elif meth=='milp_rand': out.update(milp(I,np.random.default_rng(s).random(I.m),T))
    elif meth=='milp_greedy':
        degW=np.array([len(x) for x in I.inc]); out.update(milp(I,np.array([sum(degW[e] for e in T) for T in I.les],float),T))
    elif meth=='milp_bp': out.update(milp(I,-bp_lmarg(I),T))
    elif meth=='lpfrac': out.update(frac=lp_integral(I))
    elif meth=='dpll_bp': out.update(dpll_bp(I,T))
    elif meth=='dpll_feat': out.update(dpll_bp(I,T,use_bp=False,score=features(I)['sum 1/degW']))
    elif meth=='bpdec': out.update(bp_decimate(I))
    elif meth=='walk': out.update(walk(I,T))
    elif meth=='kernel': out.update(kernel(I))
    print(json.dumps(out),flush=True)
