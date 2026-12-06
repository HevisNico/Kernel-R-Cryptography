import json,sys,numpy as np,collections
rows=[json.loads(l) for l in open(sys.argv[1]) if l.startswith('{')]
key=lambda r:(r.get('theta'),r.get('delta'),r['q'],r['E'],r['lam'],r['N'])
g=collections.defaultdict(list)
for r in rows: g[key(r)].append(r)
for k in sorted(g):
    v=g[k]; c=[r['conflicts'] if r['res'] else np.inf for r in v]
    print(k,'P=%d'%v[0]['P'],'n=%d'%len(v),'solved=%d'%sum(r['res'] is True for r in v),
      'median_conf=%s'%np.median(c),'max=%s'%max(c),'med_time=%.1f'%np.median([r['time'] for r in v]),
      'verified=%s'%all(r['verified'] in (True,None) for r in v),'true_order_found=%d'%sum(bool(r['same_as_true']) for r in v))
