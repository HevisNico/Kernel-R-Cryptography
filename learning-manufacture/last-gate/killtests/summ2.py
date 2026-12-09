import os
import json, collections, numpy as np
recs = [json.loads(l) for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'logs', 't2_raw.jsonl'))]
cells = collections.defaultdict(list)
for r in recs: cells[(r['n'], r['d'], r['fam'])].append(r)
print("n d fam girth | local_C0 min | rand_k1(C1) | adv C0 min | adv C1 min | adv C2 min (S,IN,OUT) | C2min/n | C2 median found")
for k in sorted(cells):
    rs = cells[k]
    lc = min(r['local_C0'][0] for r in rs if r['local_C0'])
    a = {lev: min((r[f'adv_C{lev}'] for r in rs if r[f'adv_C{lev}']), key=lambda t: t[0]) for lev in (0, 1, 2)}
    allc2 = [s for r in rs for s in r['adv_C2_sizes']]
    print(k[0], k[1], k[2], rs[0]['girth'], '|', lc, '|', [r['rand_k1'] for r in rs], '|', a[0][0], '|', a[1][0], '|', a[2], f'| {a[2][0]/k[0]:.3f} | {np.median(allc2):.0f}')
# failure rate profile of random C1-compatible triples, aggregated
print("random C1-compatible triples: uncoverable fraction by k (aggregated over instances)")
for k in sorted(cells):
    agg = collections.defaultdict(lambda: [0, 0])
    for r in cells[k]:
        for kk, cov, tot, rej in r['rand_detail']: agg[kk][0] += tot - cov; agg[kk][1] += tot
    print(k, ' '.join(f"{kk}:{a[0]}/{a[1]}" for kk, a in sorted(agg.items()) if kk <= 14))
