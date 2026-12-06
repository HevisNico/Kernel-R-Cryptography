import json, math, numpy as np
from collections import defaultdict
R=defaultdict(list)
for l in open('fin_res.jsonl'):
    d=json.loads(l); R[(d['n'],d['c'],d['src'])].append(d)
print("| n | c | src | inst | N med | M/N | frac Z>=1 (meas) | med Z=covers-1 (meas; * = lower bound) | mean ln(1+Z) meas | med E_ann[Z] | med E_cfg[Z|deg] | P(Z>=1) bound mean min(1,E_cfg) | x* cfg |")
for k in sorted(R):
    v=R[k]; n,c,src=k
    Z=np.array([d['covers']-1 for d in v]); inc=not all(d['complete'] for d in v)
    Ea=np.array([math.exp(d['lnEann']) for d in v]); Ec=np.array([math.exp(d['lnEcfg']) for d in v])
    print(f"| {n} | {c} | {src.split('.')[0]} | {len(v)} | {np.median([d['N'] for d in v]):.0f} | {np.mean([d['M']/d['N'] for d in v]):.2f} | {np.mean(Z>=1):.2f} | {np.median(Z):.0f}{'*' if inc else ''} | {np.mean(np.log1p(Z)):.2f} | {np.median(Ea):.3g} | {np.median(Ec):.3g} | {np.mean(np.minimum(1,Ec)):.2f} | {np.median([d['rc'] for d in v if d['rc']]):.2f} |")
