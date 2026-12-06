import json,sys,numpy as np,collections
d=collections.defaultdict(list)
for l in open(sys.argv[1]):
    r=json.loads(l); d[(r['c'],r['n'])].append(r)
for k in sorted(d):
    rs=d[k]; cf=[r['conflicts'] if r['status'] else float('inf') for r in rs]
    print(k,len(rs),'solved',sum(1 for r in rs if r['status']),'verified',sum(1 for r in rs if r.get('verified')),'med',np.median(cf),'ports_med',np.median([r['ports'] for r in rs if r['status']] or [0]))
