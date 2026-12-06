import json,sys,statistics as st
from collections import defaultdict
D=defaultdict(list)
for f in sys.argv[1:]:
    for l in open(f):
        x=json.loads(l); D[(x['meth'],x['ratio'],x['n'])].append(x)
for k in sorted(D):
    xs=D[k]; m=k[0]
    key='conflicts' if m.startswith('cad') else ('nodes' if ('dpll' in m or 'milp' in m) else ('steps' if m=='walk' else None))
    solved=sum(1 for x in xs if x.get('solved'))
    vals=[x.get(key) for x in xs] if key else None
    extra=''
    if m=='walk': extra=' best_unc='+str([x.get('best_uncovered') for x in xs])
    if m in('kernel','lpfrac','bpdec'): extra=' '+str([{kk:v for kk,v in x.items() if kk not in('ratio','n','s','meth')} for x in xs])
    print(f"{m:12s} k/n={k[1]} n={k[2]:4d} solved {solved}/{len(xs)} {key}={vals} med={st.median([v for v in vals if v is not None]) if vals and None not in vals else '-'} t={[x.get('time') for x in xs]}{extra}")
