# Exhaustive / pruned DFS over single-pass orders (q=1, E=1), small sizes.
import numpy as np, json, itertools, time, sys
from bsf import Instance
from satenc import solve, encode
from pysat.solvers import Solver
M=10; TH=5; DL=1
def dfs(inst, find_all=True, node_limit=None):
    """DFS over prefixes. Sound pruning: a synapse whose current value != target and
    is covered by no remaining pattern => dead. Returns (nodes, nsol, nodes_to_first)."""
    P=inst.P; Jf=inst.Jf
    covers=inst.X.astype(bool)
    stats=dict(nodes=0,nsol=0,first=None)
    def rec(J, rem, t, covrem):
        stats['nodes']+=1
        if node_limit and stats['nodes']>node_limit: raise StopIteration
        wrong=(J!=Jf)
        if (wrong & (covrem==0)).any(): return
        if not rem:
            stats['nsol']+=1
            if stats['first'] is None: stats['first']=stats['nodes']
            if not find_all: raise StopIteration
            return
        for mu in list(rem):
            J2=J.copy(); inst.step(J2,mu,t)
            rem.remove(mu); covrem2=covrem-inst.X[mu]
            rec(J2,rem,t+1,covrem2)
            rem.add(mu)
    try: rec(inst.J0.copy(), set(range(P)), 0, inst.X.sum(0).astype(int))
    except StopIteration: pass
    return stats
if __name__=='__main__':
    # validation: brute force count vs DFS count vs SAT enumeration count
    for seed in range(5):
        inst=Instance(20,6,M,TH,DL,seed=seed); inst.plant(np.random.default_rng(seed+99))
        bf=sum((inst.run(p)==inst.Jf).all() for p in itertools.permutations(range(6)))
        st=dfs(inst)
        cl,x,pool=encode(inst); n=0
        with Solver(name='cadical195',bootstrap_with=cl) as s:
            while s.solve():
                ms=set(l for l in s.get_model() if l>0)
                s.add_clause([-x[mu,t] for mu in range(6) for t in range(6) if x[mu,t] in ms]); n+=1
        print('validate',seed,bf,st['nsol'],n,flush=True); assert bf==st['nsol']==n
    out=[]
    for N in [20,40]:
      for lam in [0.5,1,2,3,4]:
        P=int(round(lam*N/M))
        if P<2 or P>9: continue
        for k in range(10):
            seed=50000+N*1000+int(lam*10)*10+k
            inst=Instance(N,P,M,TH,DL,seed=seed); inst.plant(np.random.default_rng(seed+1))
            t0=time.time(); st=dfs(inst); t=time.time()-t0
            import math
            r=dict(N=N,lam=lam,P=P,k=k,orders=math.factorial(P),nsol=st['nsol'],
                   frac_sol=st['nsol']/math.factorial(P),dfs_nodes=st['nodes'],nodes_to_first=st['first'],time=t)
            print(json.dumps(r),flush=True); out.append(r)
    json.dump(out,open('exp2.json','w'),indent=1)
