import sys, subprocess, json, time
from common import inst, two_core, verify
def grow(n,c,seed,maxm=60,limit=10**10,ports=None):
    L=inst(n,c,seed); core=set(two_core(n,L))
    if ports is not None:  # dense-core restriction: only lessons inside the given port set
        core={i for i in core if all(p in ports for p in L[i])}
    s=f"{n} {len(L)}\n"+"\n".join(f"{a} {b} {d} {int(i in core)}" for i,(a,b,d) in enumerate(L))
    t=time.time(); o=subprocess.run(['./grow',str(maxm),str(limit)],input=s,capture_output=True,text=True).stdout.split('\n')
    h=o[0].split(); res=dict(n=n,c=c,seed=seed,status=h[0],m=int(h[1]),nodes=int(h[2]),time=round(time.time()-t,2))
    if h[0]=='FOUND':
        A=list(map(int,o[1].split()[1:])); B=list(map(int,o[2].split()[1:])); res['verified']=verify(L,A,B)
    return res
if __name__=='__main__':
    for c in [3,4,6,8]:
        for n in [60,90,120]: print(grow(n,c,0,limit=10**8),flush=True)
