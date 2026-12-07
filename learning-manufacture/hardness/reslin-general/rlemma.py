"""Exact test of the constant-repair reducibility lemma (deglex, Boolean ring over GF(2)).
Lemma R: W ⊆ U constraint sets, J = vars(W) ∪ vars(m). If a partial assignment alpha on
vars(U)\\J satisfies every constraint of U\\W, then m reducible mod I(U) => m reducible mod I(W).
We test it exhaustively for all monomials m (deg<=3) with vars(m) ⊆ J0 for J0 = vars(W) ∪ (a few
extra vars), on random small clusters, and count violations; and we count violations for
pairs (W,U) WITHOUT a repair (control) to see that the hypothesis is doing the work.
Reducibility: m reducible mod I(X) iff eval_X(m) lies in the span of eval_X(m') over m' < m
(deglex), where eval_X is evaluation on Sat(X) restricted to V (outside vars are free)."""
import sys, random, itertools
sys.path.insert(0,'.')
from bnd import PRED_TT, pred_from_hex
def sat_points(V,cons,P):
    idx={v:i for i,v in enumerate(V)}; pts=[]
    # backtracking over V in order
    order=V; L=len(V)
    cons_by_last={}
    for (S,y) in cons:
        last=max(idx[v] for v in S); cons_by_last.setdefault(last,[]).append((S,y))
    a=[0]*L
    def rec(i):
        if i==L:
            pts.append(sum(b<<t for t,b in enumerate(a))); return
        for b in (0,1):
            a[i]=b
            if all(P([a[idx[v]] for v in S])==y for (S,y) in cons_by_last.get(i,[])): rec(i+1)
    rec(0); return pts
def monomials(vars_,d):
    out=[]
    for r in range(d+1):
        for c in itertools.combinations(sorted(vars_),r): out.append(c)
    return out
def deglex_key(mn): return (len(mn), mn)   # admissible: degree, then lex on sorted tuples
def reducible_set(V,pts,mons_all,test):
    """return set of monomials in 'test' that are reducible: process mons_all in increasing order."""
    idx={v:i for i,v in enumerate(V)}
    basis={}  # pivot bit -> vector
    red=set()
    for mn in sorted(mons_all,key=deglex_key):
        mask=sum(1<<idx[v] for v in mn)
        vec=0
        for t,p in enumerate(pts):
            if p&mask==mask: vec|=1<<t
        # reduce
        while vec:
            h=vec.bit_length()-1
            if h in basis: vec^=basis[h]
            else: break
        if vec: basis[vec.bit_length()-1]=vec
        elif mn in test: red.add(mn)
    return red
def run(pred,trials,seed,n=24,k=5,d=3):
    P=PRED_TT[pred] if pred in PRED_TT else pred_from_hex(*pred.split(':')[:1],int(pred.split(':')[1]))
    rng=random.Random(seed); stats={'rep':[0,0],'norep':[0,0]}
    for tr in range(trials):
        # cluster: chain of 3-4 constraints sharing variables
        nc=rng.choice([3,4]); S=[rng.sample(range(n),k)]
        while len(S)<nc:
            base=rng.choice(S); sh=rng.sample(base,rng.choice([1,1,1,2]))
            rest=rng.sample([v for v in range(n) if v not in sh],k-len(sh)); s=sh+rest; rng.shuffle(s); S.append(s)
        y=[rng.randrange(2) for _ in S]
        cons=list(zip(S,y))
        # W = first w constraints, U = all
        w=rng.choice(range(1,nc))
        W=cons[:w]; U=cons
        varsW=sorted({v for s,_ in W for v in s}); varsU=sorted({v for s,_ in U for v in s})
        extra=rng.sample([v for v in varsU if v not in varsW],min(rng.choice([0,0,1,2]),len([v for v in varsU if v not in varsW])))
        J=set(varsW)|set(extra)
        # repair check: alpha on varsU \ J satisfying U\W
        free=[v for v in varsU if v not in J]
        rep=False
        for a in itertools.product((0,1),repeat=len(free)) if len(free)<=14 else []:
            asg=dict(zip(free,a))
            ok=True
            for s,yy in U[w:]:
                # constraint must be satisfied for all values of its J-variables
                jv=[v for v in s if v in J]
                for c in itertools.product((0,1),repeat=len(jv)):
                    z=dict(asg); z.update(zip(jv,c))
                    if P([z[v] for v in s])!=yy: ok=False;break
                if not ok: break
            if ok: rep=True;break
        V=varsU
        ptsU=sat_points(V,U,P); ptsW=sat_points(V,W,P)
        if not ptsU: continue
        mons=monomials(V,d); test=set(monomials(J,d))
        rU=reducible_set(V,ptsU,mons,test); rW=reducible_set(V,ptsW,mons,test)
        viol=len(rU-rW)
        key='rep' if rep else 'norep'
        stats[key][0]+=1; stats[key][1]+=(viol>0)
        if rep and viol: print('VIOLATION with repair!',S,y,w,J)
    print(pred,'clusters with repair: %d, with a violation: %d | without repair: %d, with a violation: %d'%(stats['rep'][0],stats['rep'][1],stats['norep'][0],stats['norep'][1]))
if __name__=='__main__':
    run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
