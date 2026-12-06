import json, numpy as np
from collections import defaultdict
R=defaultdict(list)
for l in open('nulls.jsonl'):
    d=json.loads(l); R[(d['n'],d['c'])].append(d)
print("| n | c | inst | M/N | natural: frac Z>=1, median Z, mean ln(1+Z) | degree-preserving shuffle (D) | uniform decoys (U) | re-drawn P, natural decoys (Pr) | incomplete (nat/D/U/Pr) |")
for k in sorted(R):
    v=R[k]
    def s(key):
        Z=np.array([d[key][0]-1 for d in v]); return f"{np.mean(Z>=1):.2f}, {np.median(Z):.0f}, {np.mean(np.log1p(Z)):.2f}"
    inc="/".join(str(sum(1 for d in v if not d[key][1])) for key in ['nat','D','U','Pr'])
    print(f"| {k[0]} | {k[1]} | {len(v)} | {np.mean([d['M']/d['N'] for d in v]):.2f} | {s('nat')} | {s('D')} | {s('U')} | {s('Pr')} | {inc} |")
