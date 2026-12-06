import subprocess, json, sys, itertools
from concurrent.futures import ThreadPoolExecutor
meths=sys.argv[1].split(','); ratios=[int(x) for x in sys.argv[2].split(',')]; ns=[int(x) for x in sys.argv[3].split(',')]
T=float(sys.argv[4]); reps=int(sys.argv[5]); out=open(sys.argv[6],'a')
dead=set()
def run(a):
    r,n,s,m=a
    try:
        p=subprocess.run(['python3','attack.py',str(r),str(n),str(s),m,str(T)],capture_output=True,text=True,timeout=T*2+60)
        return json.loads(p.stdout.strip().splitlines()[-1])
    except Exception as e:
        return dict(ratio=r,n=n,s=s,meth=m,solved=False,err=str(e)[:80])
with ThreadPoolExecutor(4) as ex:
    for n in ns:
        tasks=[(r,n,s,m) for r in ratios for m in meths for s in range(reps) if (r,m) not in dead]
        res=list(ex.map(run,tasks))
        for x in res: out.write(json.dumps(x)+'\n')
        out.flush()
        for r in ratios:
            for m in meths:
                xs=[x for x in res if x['ratio']==r and x['meth']==m]
                if xs and m not in ('kernel','lpfrac','bpdec') and not any(x.get('solved') for x in xs): dead.add((r,m))
        print('done n',n,'dead',sorted(dead),flush=True)
