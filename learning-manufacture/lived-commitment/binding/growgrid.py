import sys, json
from grow import grow
from common import inst
ns=list(map(int,sys.argv[1].split(','))); cs=list(map(float,sys.argv[2].split(','))); S=int(sys.argv[3]); lim=int(float(sys.argv[4]))
dense=len(sys.argv)>5 and sys.argv[5]=='dense'
for n in ns:
    for c in cs:
        for s in range(S):
            ports=None
            if dense:  # dense core: ports with degree >= 3c (above-mean), induced lessons only
                L=inst(n,c,s); deg=[0]*n
                for l in L:
                    for p in l: deg[p]+=1
                ports={p for p in range(n) if deg[p]>=3*c}
            r=grow(n,c,s,limit=lim,ports=ports); r['dense']=dense; print(json.dumps(r),flush=True)
