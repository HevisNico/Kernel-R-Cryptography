import json, sys, collections
L=json.load(open(sys.argv[1]))
for e in L:
  if e['cell'][0]=='o' or e['db']>1e-9:
    print(e['lesson'],e['cell'],[round(a,3) for a in e['arr']],[round(f,3) for f in e['fires']],round(e['db'],3))
spread=collections.defaultdict(lambda:(0,None))
for e in L:
  k=(e['lesson'][:8],e['cell'][0]+(str(e['cell'][3]>14 and 4 or (e['cell'][3]>6 and 3 or (e['cell'][3]>2 and 2 or (e['cell'][3]>0 and 1 or 0)))) if e['cell'][0]=='t' else ''))
  if len(e['arr'])>1:
    s=e['arr'][-1]-e['arr'][0]
    if s>spread[k][0]: spread[k]=(s,e['fires'][0]-e['arr'][0] if e['fires'] else None)
for k,v in sorted(spread.items()): print('spread',k,round(v[0],3),'fire-first',v[1] and round(v[1],3))
