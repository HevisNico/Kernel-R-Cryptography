"""Timing slacks of every skewed FIRE batch in a simulation log, evaluated at the worst b of the
cell's band (not the simulated b): early (ERROR of an early pulse starts after the FIRE) and late
(a late pulse finishes its ERROR before reopen: learning cells; its tail cannot refire: saturated
OR cells)."""
import json, sys, collections
from consts import *
U0={1:tail_u0(4.012),2:tail_u0(8.024)}
def slacks(log, band, sat=True):
    res=collections.defaultdict(lambda: dict(early=9,late=9,knock=0,n=0))
    for e in log:
        if len(e['arr'])<2 or not e['fires']: continue
        k=e['cell'][0]; les=e['lesson']; lt='pair' if les.startswith('(') else les
        tf=e['fires'][0]; arr=e['arr']; bh=band[k]
        r=res[(lt,k)]; r['n']+=1
        early=[a for a in arr if a<tf]; late=[a for a in arr if a>tf-MARKEND_max]
        orcell = sat and k in ('ua','ub','t')
        if not orcell:
            for a in early: r['early']=min(r['early'],a+ERRSTART_min-tf)
        for a in late:
            if orcell: s=tf+prot_min(bh)-U0[min(2,len(late))]-a
            else: s=tf+prot_min(bh)-ERREND_max-a
            r['late']=min(r['late'],s)
        r['knock']=max(r['knock'],len([a for a in arr if a>tf-MARKEND_max]))
    return res
if __name__=='__main__':
    band=dict(r=0.0801,ua=1.1,ub=1.1,d=1.1,t=1.1,o=float(sys.argv[2]) if len(sys.argv)>2 else 0.7801)
    L=json.load(open(sys.argv[1]))
    for k,v in sorted(slacks(L,band).items()): print(k,{a:(round(b,3) if isinstance(b,float) else b) for a,b in v.items()})
