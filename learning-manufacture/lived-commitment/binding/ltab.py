import json,collections,numpy as np
d=collections.defaultdict(list)
for l in open('lll.jsonl'):
    r=json.loads(l); d[(r['c'],r['n'])].append(r)
print('| c | n | inst | lattice dim K | LLL time s | LLL min ‖x‖² | inst with switch (LLL / +BKZ-20, incl. pair ±) | switches in reduced basis LLL / BKZ (median) | BKZ time s |')
print('|---|---|---|---|---|---|---|---|---|')
for k in sorted(d, key=lambda k:(k[1],k[0])):
    rs=d[k]
    a=sum((r['lll_direct']+r['lll_pair'])>0 for r in rs); b=sum((r['bkz20_direct']+r['bkz20_pair']+r['lll_direct']+r['lll_pair'])>0 for r in rs)
    print(f"| {k[0]:g} | {k[1]} | {len(rs)} | {rs[0]['K']} | {np.median([r['t_lll'] for r in rs]):.1f} | {int(np.median([r['lll_min_norm2'] for r in rs]))} | {a}/{len(rs)} / {b}/{len(rs)} | {np.median([r['lll_direct'] for r in rs]):.0f} / {np.median([r['bkz20_direct'] for r in rs]):.0f} | {np.median([r['t_bkz'] for r in rs]):.1f} |")
