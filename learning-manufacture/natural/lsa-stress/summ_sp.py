import json, numpy as np, collections, sys
R=[json.loads(l) for l in open('sp_res.jsonl')]
g=collections.defaultdict(list)
for r in R: g[(r['c'],r['n'])].append(r)
print('| c | n | inst | mean |W| | Sigma/port (SP complexity) | W0 (frac unfrozen) | AUC SP | AUC BP | SP-dec greedy succ | SP-dec any of 8 | BP-dec any of 8 | CaDiCaL plain median conf (solved) | CaDiCaL+SP phases median conf (solved) |')
print('|'+'---|'*15)
for (c,n),L in sorted(g.items()):
    f=lambda k: np.mean([x[k] for x in L])
    cp=[x['cad_plain'] for x in L]; cs=[x['cad_sp'] for x in L]
    print(f"| {c} | {n} | {len(L)} | {f('w'):.0f} | {f('sigma_per_port'):+.3f} | {f('sp_W0'):.2f} | {f('auc_sp'):.3f} | {f('auc_bp'):.3f} | {sum(x['sp_dec0'] for x in L)}/{len(L)} | {sum(x['sp_dec_any'] for x in L)}/{len(L)} | {sum(x['bp_dec_any'] for x in L)}/{len(L)} | {np.median([x['conflicts'] for x in cp]):.0f} ({sum(x['ok'] for x in cp)}/{len(L)}) | {np.median([x['conflicts'] for x in cs]):.0f} ({sum(x['ok'] for x in cs)}/{len(L)}) |")
