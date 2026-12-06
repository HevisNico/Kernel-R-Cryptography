import sys, time, json
from multiprocessing import Pool
from pysat.solvers import Solver
from pysat.formula import IDPool
from common import inst, two_core, verify
def run(args):
    n,c,seed,budget=args
    L=inst(n,c,seed); core=two_core(n,L)
    pool=IDPool(); a={i:pool.id(('a',i)) for i in core}; b={i:pool.id(('b',i)) for i in core}
    cl=[[-a[i],-b[i]] for i in core]
    inc=[[] for _ in range(n)]
    for i in core:
        for p in L[i]: inc[p].append(i)
    for p in range(n):
        A=[a[i] for i in inc[p]]; B=[b[i] for i in inc[p]]
        for lits in (A,B):
            for x in range(len(lits)):
                for y in range(x+1,len(lits)): cl.append([-lits[x],-lits[y]])
        for x in A: cl.append([-x]+B)
        for y in B: cl.append([-y]+A)
    cl.append([a[i] for i in core])
    t=time.time()
    with Solver(name='cadical195',bootstrap_with=cl) as s:
        s.conf_budget(budget); r=s.solve_limited(); st=s.accum_stats()
        res=dict(n=n,c=c,seed=seed,k=len(L),core=len(core),status=r,conflicts=st['conflicts'],time=round(time.time()-t,2))
        if r:
            m=set(x for x in s.get_model() if x>0)
            A=[i for i in core if a[i] in m]; B=[i for i in core if b[i] in m]
            res.update(verified=verify(L,A,B),lessons=len(A),ports=3*len(A))
    return res
if __name__=='__main__':
    budget=int(sys.argv[1]); out=sys.argv[2]; ns=list(map(int,sys.argv[3].split(','))); cs=list(map(float,sys.argv[4].split(',')))
    jobs=[(n,c,s,budget) for n in ns for c in cs for s in range(8)]
    with Pool(int(sys.argv[5]) if len(sys.argv)>5 else 2) as P, open(out,'a') as f:
        for r in P.imap_unordered(run,jobs):
            f.write(json.dumps(r)+'\n'); f.flush()
