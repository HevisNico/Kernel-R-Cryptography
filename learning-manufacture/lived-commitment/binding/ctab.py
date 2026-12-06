import json,collections,numpy as np
from fit import fit
d=collections.defaultdict(list)
for l in open('cdcl.jsonl'):
    r=json.loads(l); d[(r['c'],r['n'])].append(r)
ns=sorted({k[1] for k in d}); cs=sorted({k[0] for k in d})
print('| c | '+' | '.join(f'n={n}' for n in ns)+' | slope bits/port (R² exp) | power exp (R²) |')
print('|'+'---|'*(len(ns)+3))
for c in cs:
    row=[];pts=[]
    for n in ns:
        rs=d.get((c,n),[])
        if len(rs)<8: row.append('–' if not rs else f'({len(rs)} inst)'); continue
        cf=sorted(r['conflicts'] if r['status'] else float('inf') for r in rs); med=(cf[3]+cf[4])/2
        bad=sum(1 for r in rs if r['status'] and not r.get('verified'))
        assert bad==0
        if np.isfinite(med): row.append(f'{med:.3g}'); pts.append((n,med))
        else: row.append(f'>1e6 ({sum(1 for r in rs if r["status"])}/8)')
    s,r2e,e,r2p=fit(*zip(*pts))
    print(f'| {c:g} | '+' | '.join(row)+f' | {s:.3f} ({r2e:.2f}) | {e:.1f} ({r2p:.2f}) |')
