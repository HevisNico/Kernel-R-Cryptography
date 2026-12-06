import json, math, numpy as np
from collections import defaultdict
from fin import E_ann_terms, lse
R=defaultdict(list)
for l in open('nulls.jsonl'):
    d=json.loads(l); R[(d['n'],d['c'])].append(d)
print("| n | c | inst | mean Z_U (uniform null, exact model of E_ann) | mean E_ann(N,M) | median Z_U | median E_ann | mean Z_nat | P(Z_U>=1) | mean min(1,E_ann) |")
for k in sorted(R):
    v=R[k]
    Ea=np.array([math.exp(lse(list(E_ann_terms(d['N'],d['M']).values()))) for d in v])
    ZU=np.array([d['U'][0]-1 for d in v]); Zn=np.array([d['nat'][0]-1 for d in v])
    print(f"| {k[0]} | {k[1]} | {len(v)} | {ZU.mean():.3g} | {Ea.mean():.3g} | {np.median(ZU):.0f} | {np.median(Ea):.3g} | {Zn.mean():.3g} | {np.mean(ZU>=1):.2f} | {np.mean(np.minimum(1,Ea)):.2f} |")
