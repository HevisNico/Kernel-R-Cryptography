import json,numpy as np,collections,sys
rows=[json.loads(l) for l in open('exp3_main.log') if l.startswith('{')]
g=collections.defaultdict(list)
for r in rows: g[(r['lam'],r['N'],r['P'])].append(r['conflicts'] if r['res'] else 5e5)
for lam in sorted(set(k[0] for k in g)):
    pts=sorted((k[2],np.median(v),len(v)) for k,v in g.items() if k[0]==lam and len(v)>=4)
    P=np.array([p[0] for p in pts],float); c=np.array([max(p[1],1) for p in pts])
    sel=P>=8
    if sel.sum()<3: print(lam,pts); continue
    y=np.log(c[sel]); 
    be=np.polyfit(P[sel],y,1); bp=np.polyfit(np.log(P[sel]),y,1)
    r2=lambda f,x:1-np.sum((np.polyval(f,x)-y)**2)/np.sum((y-y.mean())**2)
    print('lam',lam,'(P,median,n)',[(int(a),b,n) for a,b,n in pts])
    print('   exp fit: conflicts ~ exp(%.4f P) [x%.2f per +10 patterns] R2=%.3f | power fit: P^%.2f R2=%.3f'%(be[0],np.exp(10*be[0]),r2(be,P[sel]),bp[0],r2(bp,np.log(P[sel]))))
