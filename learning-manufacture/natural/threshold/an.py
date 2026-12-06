import json,statistics as st,glob,sys
from collections import defaultdict
D=defaultdict(list)
for fn in glob.glob('res_*.jsonl'):
    for l in open(fn): d=json.loads(l); D[(d['n'],d['ratio'])].append(d)
ns=sorted({k[0] for k in D}); rs=sorted({k[1] for k in D})
def med(x): return st.median(x) if x else float('nan')
print("median conflicts [unsolved/count]")
print("k/n   "+"".join(f"{n:>16}" for n in ns))
for r in rs:
    row=f"{r:<6}"
    for n in ns:
        L=D.get((n,r),[])
        if not L: row+=f"{'-':>16}"; continue
        u=sum(d['sat'] is None for d in L)
        row+=f"{med([d['conf'] for d in L]):>10.0f}[{u}/{len(L)}]"
    print(row)
print("\nstructure (pooled over n): lessons-in-W/port, kernel frac of W, largest comp frac of W, |W|/n")
print("k/n   "+"".join(f"{n:>26}" for n in ns))
for r in rs:
    row=f"{r:<6}"
    for n in ns:
        L=D.get((n,r),[])
        if not L: row+=f"{'-':>26}";continue
        row+=f"  {med([d['inside']/d['W'] for d in L]):5.2f} {med([d['kports']/d['W'] for d in L]):5.2f} {med([d['kcomp']/d['W'] for d in L]):5.2f} {med([d['W']/n for d in L]):5.2f}"
    print(row)
print("\ncover counts n<=75: (median, min, max, frac unique, capped)")
for r in rs:
    row=f"{r:<6}"
    for n in [60,75]:
        L=[d for d in D.get((n,r),[]) if 'ncov' in d]
        if L: c=[d['ncov'] for d in L]; row+=f"  n={n}: med {med(c)} min {min(c)} max {max(c)} uniq {sum(x==1 for x in c)}/{len(c)} capped {sum(d['capped'] for d in L)}"
    print(row)
