"""SAT search for k-ary predicates that are s-stifled (both outputs) and t-resilient.
usage: python3 satsearch.py k s t [nsol]"""
import sys, itertools
sys.path.insert(0,'.')
from pysat.solvers import Cadical153 as Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from boolprops import *
k,s,t=map(int,sys.argv[1:4]); nsol=int(sys.argv[4]) if len(sys.argv)>4 else 3
N=1<<k; pool=IDPool(); X=[pool.id(('x',x)) for x in range(N)]
cl=[]
def sub(fixed):  # fixed: dict pos->bit
    return [x for x in range(N) if all(((x>>i)&1)==b for i,b in fixed.items())]
for B in itertools.combinations(range(k),s):
    O=[i for i in range(k) if i not in B]
    for b in (0,1):
        auxs=[]
        for a in range(1<<len(O)):
            pts=sub({O[r]:(a>>r)&1 for r in range(len(O))})
            z=pool.id(('f',B,b,a)); auxs.append(z)
            for x in pts: cl.append([-z, X[x] if b else -X[x]])
        cl.append(auxs)
for w in range(0,t+1):
    for T in itertools.combinations(range(k),w):
        for a in range(1<<w):
            pts=sub({T[r]:(a>>r)&1 for r in range(w)})
            enc=CardEnc.equals(lits=[X[x] for x in pts],bound=len(pts)//2,vpool=pool,encoding=EncType.seqcounter)
            cl.extend(enc.clauses)
S=Solver(bootstrap_with=cl); found=0
while found<nsol and S.solve():
    m=set(l for l in S.get_model() if l>0)
    tt=sum(1<<x for x in range(N) if X[x] in m)
    f=tt_list(tt,k)
    print(hex(tt),'deg',degree(f,k),'res',resilience(f,k),'imm',immunity(f,k),'stifle',stifle_level(f,k),'corr1',max_corr(f,k,1),'corr2',round(max_corr(f,k,2),3),flush=True)
    S.add_clause([(-X[x] if X[x] in m else X[x]) for x in range(N)]); found+=1
if found==0: print('UNSAT')
