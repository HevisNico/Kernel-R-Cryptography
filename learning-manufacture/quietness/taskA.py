import random,time,sys,pickle
from multiprocessing import Pool
from common import *
d=4
def ov(a,b,n): return len(a&b)/(n//3)
def job(args):
    kind,n,seed,target,tlim=args
    rng=random.Random(seed); out=[]; tot=0; t0=time.time()
    while len(out)<target and time.time()-t0<tlim:
        if kind=='P':
            L,P=gen_planted(n,d,rng); S=enum_covers(n,L); tot+=1
            assert P in S
        else:
            L,_=gen_null(n,d,rng); S=enum_covers(n,L); tot+=1
            if not S: continue
            P=None
        rec={'Z':len(S)}
        if len(S)>=2:
            Sl=list(S)
            a,b=rng.sample(Sl,2); rec['ov_rr']=ov(a,b,n)
            if P is not None:
                o=rng.choice([s for s in Sl if s!=P]); rec['ov_pr']=ov(P,o,n)
                # rank of plant by mean overlap with the other solutions
                mo=[sum(ov(s,t,n) for t in Sl if t is not s)/(len(Sl)-1) for s in Sl]
                pi=Sl.index(P); less=sum(x<mo[pi] for x in mo); eq=sum(x==mo[pi] for x in mo)-1
                rec['rank']=(less+rng.random()*(eq+1))/len(Sl)  # randomized PIT, U(0,1) under exchangeability
        out.append(rec)
    return kind,n,tot,out
if __name__=="__main__":
    jobs=[]
    cfg={24:(2000,1500),30:(2000,1200),36:(2000,800),42:(2000,500),48:(2000,400),54:(1000,250),60:(1000,200)}
    for n,(np_,nn) in cfg.items():
        for c in range(4):
            jobs.append(('P',n,1000+n*10+c,np_//4,120))
            jobs.append(('N',n,5000+n*10+c,nn//4,200))
    res={}
    with Pool(4) as p:
        for kind,n,tot,out in p.imap_unordered(job,jobs):
            r=res.setdefault((kind,n),{'tot':0,'out':[]}); r['tot']+=tot; r['out']+=out
            print(kind,n,tot,len(out),flush=True)
    pickle.dump(res,open('taskA.pkl','wb'))
