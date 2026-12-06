# Per-level cost of the exact growth search: cumulative nodes to exhaust depth m (no switch of size <m exists).
import sys, subprocess, json
from common import inst, two_core
n=int(sys.argv[1]); c=float(sys.argv[2]); S=int(sys.argv[3]); maxm=int(sys.argv[4]); lim=sys.argv[5]
for seed in range(S):
    L=inst(n,c,seed); core=set(two_core(n,L))
    s=f"{n} {len(L)}\n"+"\n".join(f"{a} {b} {d} {int(i in core)}" for i,(a,b,d) in enumerate(L))
    o=subprocess.run(['./growlev',str(maxm),lim],input=s,capture_output=True,text=True)
    lev={int(l.split()[1]):int(l.split()[2]) for l in o.stderr.split('\n') if l.startswith('LEVEL')}
    print(json.dumps(dict(n=n,c=c,seed=seed,levels=lev,result=o.stdout.split('\n')[0])),flush=True)
