import json,collections,numpy as np
from fit import fit
d=collections.defaultdict(list)
for l in open('grow.jsonl'):
    r=json.loads(l); d[(r['c'],r['n'])].append(r)
ns=sorted({k[1] for k in d}); cs=sorted({k[0] for k in d})
print('| c | '+' | '.join(f'n={n}' for n in ns)+' | slope (R²) | power (R²) |'); print('|'+'---|'*(len(ns)+3))
for c in cs:
    row=[];pts=[]
    for n in ns:
        rs=d.get((c,n),[])
        if len(rs)<8: row.append('–' if not rs else f'({len(rs)})'); continue
        assert all(r.get('verified') for r in rs if r['status']=='FOUND')
        v=sorted(r['nodes'] if r['status']=='FOUND' else float('inf') for r in rs); med=(v[3]+v[4])/2
        mm=int(np.median([r['m'] for r in rs]))
        if np.isfinite(med): row.append(f'{med:.2g} [m{mm}]'); pts.append((n,med))
        else: row.append(f'>3e9 ({sum(r["status"]=="FOUND" for r in rs)}/8)')
    s,r2e,e,r2p=fit(*zip(*pts))
    print(f'| {c:g} | '+' | '.join(row)+f' | {s:.3f} ({r2e:.2f}) | {e:.1f} ({r2p:.2f}) |')
