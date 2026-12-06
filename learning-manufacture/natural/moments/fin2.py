import json, math, numpy as np
from collections import defaultdict
from nat import instance
from fin import E_cfg_terms, lse
base=__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..', 'plurality', '')
rows=[json.loads(l) for fn in ['res_60.jsonl','res_120.jsonl','count.jsonl'] for l in open(base+fn)]
R=defaultdict(list)
for d in rows:
    L,P,W,ins,dec=instance(d['n'],d['c'],d['seed']); N=len(W); M=len(dec); m=N//3
    deg={v:0 for v in W}
    for j in dec:
        for v in L[j]: deg[v]+=1
    w=[deg[L[j][0]]*deg[L[j][1]]*deg[L[j][2]] for j in P]
    t=E_cfg_terms(N,M,w); rs=sorted(t); E=np.array([math.exp(t[r]) for r in rs])
    ov=1-np.sum(np.array(rs)*E)/(m*E.sum())
    # predicted nearest distance: smallest r with cumulative expected count >= 1 (if total>=1)
    cum=np.cumsum(E); near=rs[int(np.argmax(cum>=1))]/m if cum[-1]>=1 else None
    R[(d['n'],d['c'])].append(dict(ov_pred=ov,near_pred=near,ov_meas=d.get('ovl'),mind=d.get('mind'),m=m,complete=d['complete']))
print("| n | c | pred mean overlap other/P | meas mean overlap (res_*) | pred nearest dist /|P| (median) | meas min dist /|P| (median, complete counts only) |")
for k in sorted(R):
    v=R[k]
    om=[x['ov_meas'] for x in v if x['ov_meas'] is not None]
    nd=[x['near_pred'] for x in v if x['near_pred'] is not None]
    md=[x['mind']/x['m'] for x in v if x['mind'] is not None and x['complete']]
    f=lambda a: f"{np.median(a):.2f}" if a else "-"
    print(f"| {k[0]} | {k[1]} | {np.mean([x['ov_pred'] for x in v]):.2f} | {np.mean(om) if om else float('nan'):.2f} | {f(nd)} | {f(md)} (n={len(md)}) |")
