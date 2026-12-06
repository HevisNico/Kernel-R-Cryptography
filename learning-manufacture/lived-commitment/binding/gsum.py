import json,collections,numpy as np,sys
from fit import fit
d=collections.defaultdict(list)
for l in open(sys.argv[1]):
    r=json.loads(l); d[(r['c'],r['n'])].append(r)
byc=collections.defaultdict(list)
for k in sorted(d):
    rs=d[k]; nodes=[r['nodes'] if r['status']=='FOUND' else float('inf') for r in rs]
    print(k,len(rs),'found',sum(r['status']=='FOUND' for r in rs),'ver',sum(bool(r.get('verified')) for r in rs),'med_nodes',np.median(nodes),'m',sorted(r['m'] for r in rs))
    if len(rs)>=8: byc[k[0]].append((k[1],np.median(nodes)))
for c,v in byc.items():
    v=[x for x in v if np.isfinite(x[1])]
    if len(v)>=3: s,r2e,e,r2p=fit(*zip(*v)); print('c',c,'slope bits/port %.4f R2exp %.3f | power exp %.2f R2pow %.3f'%(s,r2e,e,r2p))
