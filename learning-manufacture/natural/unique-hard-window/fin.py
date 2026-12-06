"""Exact finite-N first moments for real natural instances (regenerated from the plurality seeds)."""
import json, math, sys
from fractions import Fraction
#from nat import instance
from functools import lru_cache
def lnC(a,b): return math.lgamma(a+1)-math.lgamma(b+1)-math.lgamma(a-b+1)
@lru_cache(None)
def part(k): return math.factorial(3*k)//(math.factorial(k)*6**k)
@lru_cache(None)
def Dr(r): return sum((-1)**i*math.comb(r,i)*part(r-i) for i in range(r+1))
def lnint(v): 
    if v<=0: return -math.inf
    s=v.bit_length(); 
    if s<1000: return math.log(v)
    return math.log(v>>(s-900))+(s-900)*math.log(2)
def lse(a):
    a=[x for x in a if x>-math.inf]; 
    if not a: return -math.inf
    m=max(a); return m+math.log(sum(math.exp(x-m) for x in a))
def lnff(M,r): return math.lgamma(M+1)-math.lgamma(M-r+1)
def E_ann_terms(N,M):
    m=N//3; T=math.comb(N,3)-m; out={}
    for r in range(2,m+1):
        out[r]=lnC(m,r)+lnint(Dr(r))+lnff(M,r)-lnff(T,r)
    return out
def E_cfg_terms(N,M,w):
    """w: list of integer weights d1*d2*d3 of P triples (decoy degrees). config model on decoys."""
    m=len(w); e=[1]+[0]*m
    for x in w:
        for r in range(m,0,-1): e[r]+=e[r-1]*x
    out={}
    for r in range(2,m+1):
        if e[r]==0: continue
        out[r]=lnint(e[r])+math.lgamma(3*r+1)-math.lgamma(r+1)+lnff(M,r)+math.lgamma(3*M-3*r+1)-math.lgamma(3*M+1)+lnint(Dr(r))-lnint(part(r))
    return out
def analyse(n,c,seed):
    L,P,W,ins,dec=instance(n,c,seed)
    N=len(W); M=len(dec)
    deg={v:0 for v in W}
    for j in dec:
        for v in L[j]: deg[v]+=1
    w=[deg[L[j][0]]*deg[L[j][1]]*deg[L[j][2]] for j in P]
    ta=E_ann_terms(N,M); tc=E_cfg_terms(N,M,w)
    return dict(N=N,M=M,lnEann=lse(list(ta.values())),lnEcfg=lse(list(tc.values())),
                ra=max(ta,key=ta.get)/(N//3), rc=(max(tc,key=tc.get)/(N//3)) if tc else None,
                forced=sum(1 for x in w if x==0)/len(w))
if __name__=="__main__":
    base=__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..', 'plurality', '')
    rows=[]
    for fn in ['count.jsonl','res_60.jsonl','res_120.jsonl']:
        for line in open(base+fn):
            d=json.loads(line); rows.append((fn,d))
    out=open('fin_res.jsonl','w')
    for fn,d in rows:
        a=analyse(d['n'],d['c'],d['seed'])
        assert a['N']==d['W'], (a['N'],d['W'],d)
        a.update(src=fn,n=d['n'],c=d['c'],seed=d['seed'],covers=d['covers'],complete=d['complete'])
        out.write(json.dumps(a)+'\n')
    print("done",len(rows))
