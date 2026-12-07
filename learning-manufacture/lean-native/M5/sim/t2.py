import sys, random, json
from val3 import H
from sim2 import *
seed=int(sys.argv[1]); P=sys.argv[2]; Sx=json.loads(sys.argv[3]); te=float(sys.argv[4]); mode=sys.argv[5] if len(sys.argv)>5 else 'nom'
r=random.Random(seed); n=6; x=[r.randint(0,1) for _ in range(n)]
h=H('long',n,x,r)
G=G2(n,1,[PRED[P]],[Sx],design(te=te),mode=mode,seed=seed)
for k,les in enumerate(h):
    L0=len(G.log); out,lat=G.lesson2(les)
    for e in G.log[L0:]:
        if e['cell'][0]=='o': print(k,les,'O arr',[round(a,3) for a in e['arr']],'fire',[round(f,3) for f in e['fires']],'b=%.2f'%e['b'], 'g=',G.g[[i for i,p in enumerate(G.N.ports) if p['name']==('oZ',0,1)][0]],G.g[[i for i,p in enumerate(G.N.ports) if p['name']==('oZ',0,0)][0]], [o for o in out if o[1]=='oZ'][:2])
