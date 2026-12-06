import json,collections,numpy as np,subprocess
from fit import fit
def sh(c): return subprocess.run(c,shell=True,capture_output=True,text=True).stdout
out=[open('results_head.md').read()]
out.append("\n## Results\n\n### 1. CDCL (CaDiCaL 1.9.5), median conflicts over 8 instances; all switches verified\nFit on uncensored medians.\n\n"+sh('python ctab.py'))
out.append("\n### 2. Exact growth search: median nodes (8 instances) [median smallest m found]; all verified\n'>3e9 (j/8)' = median censored by node cap, j solved. Fit on uncensored medians.\n\n"+sh('python gtab.py'))
# levels
out.append("\nPer-level cost at n = 3000 (cumulative nodes to exhaust all switches with ≤ m lessons per side; none exist there):\n\n| c | seed | m≤2 | m≤3 | m≤4 | m≤5 |\n|---|---|---|---|---|---|\n")
for l in open('levels.jsonl'):
    r=json.loads(l); lv=r['levels']; out.append(f"| {r['c']:g} | {r['seed']} | "+" | ".join((f"{lv[str(m)]:.3g}" if str(m) in lv and lv[str(m)]<2e9 else '>2e9') if str(m) in lv else '–' for m in range(2,6))+" |\n")
# dense
full={(r['n'],r['c'],r['seed']):r for r in map(json.loads,open('grow.jsonl'))}
d=collections.defaultdict(list)
for l in open('grow_dense.jsonl'):
    r=json.loads(l); d[(r['c'],r['n'])].append((r,full.get((r['n'],r['c'],r['seed']))))
out.append("\nDense-core variant (ports of degree ≥ 3c, induced lessons; cap 3e8 nodes) vs full 2-core on the same instances:\n\n| c | n | inst | dense solved | dense median nodes | full median nodes | dense cheaper on | median m dense / full |\n|---|---|---|---|---|---|---|---|\n")
for k,v in sorted(d.items()):
    dn=[r['nodes'] if r['status']=='FOUND' else float('inf') for r,f in v]; fn=[f['nodes'] if f and f['status']=='FOUND' else float('inf') for r,f in v]
    out.append(f"| {k[0]:g} | {k[1]} | {len(v)} | {sum(r['status']=='FOUND' for r,f in v)} | {np.median(dn):.3g} | {np.median(fn):.3g} | {sum(a<b for a,b in zip(dn,fn))}/{len(v)} | {np.median([r['m'] for r,f in v if r['status']=='FOUND'] or [0]):.0f} / {np.median([f['m'] for r,f in v if f and f['status']=='FOUND'] or [0]):.0f} |\n")
# gf2
d=collections.defaultdict(list)
for l in open('gf2.jsonl'):
    r=json.loads(l); d[(r['c'],r['n'])].append(r)
out.append("\n### 3. GF(2) even covers + repair\n\n| c | n | inst | GF(2) kernel dim | sparsified basis weight min / median | basis vectors that are switches (median) | inst with ≥1 | SA repair from even cover | SA baseline |\n|---|---|---|---|---|---|---|---|---|\n")
for k in sorted(d,key=lambda k:(k[1],k[0])):
    rs=d[k]; st=sum(r['starts'] for r in rs)
    out.append(f"| {k[0]:g} | {k[1]} | {len(rs)} | {rs[0]['kerdim']} | {int(np.median([r['w_min'] for r in rs]))} / {int(np.median([r['w_med'] for r in rs]))} | {np.median([r['direct'] for r in rs]):.1f} | {sum(r['direct']>0 for r in rs)}/{len(rs)} | {sum(r['repair_ok'] for r in rs)}/{st} | {sum(r['baseline_ok'] for r in rs)}/{st} |\n")
# LP
d=collections.defaultdict(list)
for f in ['lpdive.jsonl','lpdive2.jsonl']:
    for l in open(f):
        r=json.loads(l); d[(r['c'],r['n'])].append(r)
out.append("\n### 4. LP relaxation + dive on the 2-core\n\n| c | n | inst | inst with ≥1 switch | per-seed success | root LP integral & valid (per seed) | LP solves per seed | LP solves per switch | median switch ports |\n|---|---|---|---|---|---|---|---|---|\n")
fits={}
for k in sorted(d):
    rs=d[k]; T=sum(r['tried'] for r in rs); S=sum(r['dive_ok'] for r in rs); R=sum(r['root_integral'] for r in rs); LP=sum(r['lps'] for r in rs)
    fp=[p for r in rs for p in r['found_ports']]
    out.append(f"| {k[0]:g} | {k[1]} | {len(rs)} | {sum(r['dive_ok']>0 for r in rs)} | {S}/{T} = {S/T:.3f} | {R/T:.3f} | {LP/T:.0f} | {(f'{LP/S:.0f}' if S else f'>{LP}')} | {np.median(fp) if fp else '–'} |\n")
    if S: fits.setdefault(k[0],[]).append((k[1],LP/S))
out.append("\nFit of LP solves per verified switch vs n (LP solve itself is polynomial):\n\n| c | slope bits/port (R²) | power exponent (R²) |\n|---|---|---|\n")
for c,v in sorted(fits.items()):
    if len(v)<3: continue
    s,r2e,e,r2p=fit(*zip(*v)); out.append(f"| {c:g} | {s:.4f} ({r2e:.2f}) | {e:.2f} ({r2p:.2f}) |\n")
out.append("\nc = 4, n = 450: 0/32 seeds (4,448 LP solves) — a power-law extrapolation from n ≤ 300 predicts ≈ 4 successes; consistent with exponential decay.\n")
out.append("\n### 5. Lattice reduction (fpylll LLL on [I | 1000·Mᵀ], then BKZ-20 on ker_Z basis)\nNote: 4 instances per cell at n ≤ 90, 2 at n = 120, 1 at n ≥ 180 (cost of LLL in dimension cn); fewer than the 8 requested.\n\n"+sh('python ltab.py'))
out.append("\nc = 4, seed 0 trend of switches appearing directly in the reduced basis: LLL 46 / 41 / 40 / 12 / 3 / 0 and BKZ-20 55 / 52 / 49 / 19 / 20 / 4 at n = 60 / 90 / 120 / 180 / 240 / 300. That is an exponential decay of roughly 0.016–0.022 bits per port in the number found per reduction, with the LLL minimum ‖x‖² growing 4 → 26. Polynomial time per run, but the success probability decays exponentially.\n")
out.append(open('results_tail.md').read())
open('results.md','w').write(''.join(out))
