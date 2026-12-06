import sys, json, statistics as st, numpy as np, collections
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from fit import fit
def load(path, keys, size):
    rows={}
    for l in open(path):
        r=json.loads(l); rows[tuple(r[k] for k in keys)+(r[size], r.get('rep', r.get('k')))]=r
    g=collections.defaultdict(lambda: collections.defaultdict(list))
    for r in rows.values(): g[tuple(r[k] for k in keys)][r[size]].append(r)
    return g
def table(path, keys, size, minsize, label):
    g=load(path,keys,size); sizes=sorted({s for k in g for s in g[k]})
    print('| series | '+' | '.join(f'{size}={s}' for s in sizes)+' | exp fit (R²) | power fit (R²) | distinct finals /100 (largest size) |')
    print('|'+'---|'*(len(sizes)+4))
    for key in sorted(g):
        cells=[]; sel=[]
        for s in sizes:
            rs=g[key].get(s)
            if not rs: cells.append('—'); continue
            vals=[r['conflicts'] if r['res'] is True else max(r['conflicts'],r['budget']) for r in rs]
            med=st.median(vals); uns=sum(r['res'] is not True for r in rs)
            assert all(r['verified'] for r in rs if r['res'] is True)
            if 2*uns>=len(rs): cells.append(f'≥{med:,.0f} ({uns}/{len(rs)} uns)')
            else:
                cells.append(f'{med:,.0f}'+(f' ({uns}/{len(rs)} uns)' if uns else '')+('' if len(rs)>=4 else f' [n={len(rs)}]'))
                if s>=minsize and len(rs)>=4: sel.append((s,max(med,1)))
        smax=max(g[key]); pd=st.mean(r['probe_distinct'] for r in g[key][smax])
        if len(sel)>=3 and max(m for _,m in sel)>1:
            f=fit(*zip(*sel)); step=sel[1][0]-sel[0][0]
            fe=f"×{np.exp(f['exp'][0]*step):.2f}/+{step}, {f['exp'][1]:.3f}"; fp=f"{size}^{f['pow'][0]:.2f}, {f['pow'][1]:.3f}"
        else: fe=fp='n/a'
        print(f'| {label(key)} | '+' | '.join(cells)+f' | {fe} | {fp} | {pd:.0f} |')
if __name__=='__main__':
    if sys.argv[1]=='A': table('expA.jsonl',['allpos'],'P',16,lambda k:'BSF q−=0')
    if sys.argv[1]=='B': table('expB.jsonl',['t','C','c'],'n',30,lambda k:f'C={k[1]}, t={k[0]}, c={k[2]:g}')
    if sys.argv[1]=='C': table('expC.jsonl',['t','C','c'],'n',60,lambda k:f't={k[0]}, C={k[1]}, c={k[2]:g}')
