import sys, json, statistics as st, numpy as np, collections
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from fit import fit
def summ(path, keys, size, minsize=0):
    rows={}
    for l in open(path):
        r=json.loads(l); rows[tuple(r[k] for k in keys)+(r[size], r.get('rep', r.get('k')))]=r
    g=collections.defaultdict(lambda: collections.defaultdict(list))
    for r in rows.values(): g[tuple(r[k] for k in keys)][r[size]].append(r)
    for key in sorted(g):
        print(dict(zip(keys,key)))
        pts=[]
        for s in sorted(g[key]):
            rs=g[key][s]
            vals=[r['conflicts'] if r['res'] is True else max(r['conflicts'],r['budget']) for r in rs]
            med=st.median(vals); uns=sum(r['res'] is not True for r in rs)
            ver=all(r['verified'] for r in rs if r['res'] is True)
            ps=st.mean(r['probe_same'] for r in rs); pd=st.mean(r['probe_distinct'] for r in rs)
            extra=''
            if 'probe_distinct_dep' in rs[0]: extra=f" dep-distinct {st.mean(r['probe_distinct_dep'] for r in rs):.0f}"
            print(f"  {size}={s}: med {med:.0f} max {max(vals)} uns {uns}/{len(rs)} ver {ver} probe_same {ps:.2f} distinct {pd:.0f}/100{extra} time_med {st.median(r['time'] for r in rs)}")
            pts.append((s,med,uns,len(rs)))
        sel=[(s,max(m,1)) for s,m,u,n in pts if s>=minsize and 2*u<n]
        if len(sel)>=3 and max(m for _,m in sel)>1:
            f=fit(*zip(*sel)); print(f"  fit {len(sel)} pts: exp x{np.exp(f['exp'][0]*(sel[1][0]-sel[0][0])):.2f}/step(+{sel[1][0]-sel[0][0]}) R2={f['exp'][1]:.3f} | pow {f['pow'][0]:.2f} R2={f['pow'][1]:.3f}")
        sp=[(s,m) for s,m,u,n in pts if 2*u<n and m>0 and s>=minsize]
        print('  local exps:', ', '.join(f"{a[0]}->{b[0]}: {np.log(b[1]/a[1])/np.log(b[0]/a[0]):.1f}" for a,b in zip(sp,sp[1:])))
if __name__=='__main__':
    summ(sys.argv[1], sys.argv[2].split(','), sys.argv[3], float(sys.argv[4]) if len(sys.argv)>4 else 0)
