import sys, json, random
from multiprocessing import Pool
from common import *
from collections import Counter, defaultdict
def grid(name):
    mode,t,C,s=RULES[name]
    if mode in (2,3): ks={8:[6,8,10],10:[8,10,11],12:[9,11]}
    else: ks={8:[8,11,14],10:[10,13,16],12:[12,15,18]}
    return [(n,k) for n in ks for k in ks[n]]
def job(arg):
    name,n,k,reps,seed=arg
    mode,t,C,s=RULES[name]; rng=random.Random(seed)
    text=""; insts={}
    for r in range(reps):
        L=curriculum(n,k,s,rng); D=[rng.choice([1,2]) for _ in L]
        text+=fmt(n,k,mode,t,C,r,L,D); insts[r]=(L,D)
    out=run_oc(text)
    res=[]; X=defaultdict(list)
    for l in out.splitlines():
        f=l.split()
        if f[0]=='X': X[int(f[1])].append(l)
        if f[0]=='R':
            d={'iid':int(f[1])}
            for kv in f[2:]:
                a,b=kv.split('='); d[a]=b
            for key in ('nst','nre','ngen','badrel','badirr','maxmc','minmc','closedmism'): d[key]=int(d[key])
            d['circ']={int(x.split(':')[0]):tuple(map(int,x.split(':')[1].split('/'))) for x in d['circ'].split(',') if x}
            res.append(d)
    ex=[]
    for d in res:
        if d['badrel']>0 and len(ex)<2:
            L,D=insts[d['iid']]; ex.append(dict(L=L,D=D,lines=X[d['iid']],n=n))
    return name,n,k,res,ex
if __name__=='__main__':
    names=sys.argv[1].split(','); reps=int(sys.argv[2])
    import zlib; jobs=[(nm,n,k,reps,zlib.crc32(f"{nm},{n},{k}".encode())) for nm in names for (n,k) in grid(nm)]
    with Pool(3) as p, open('raw.jsonl','a') as fo:
        for name,n,k,res,ex in p.imap_unordered(job,jobs):
            fo.write(json.dumps(dict(name=name,n=n,k=k,res=[{**d,'circ':{str(a):b for a,b in d['circ'].items()}} for d in res],ex=ex))+"\n"); fo.flush()
            nb=sum(1 for d in res if d['badrel']>0); mm=Counter(d['maxmc'] for d in res if d['badrel']>0)
            ci=Counter(); cc=Counter()
            for d in res:
                for a,(x,y) in d['circ'].items(): ci[a]+=x; cc[a]+=y
            cm=sum(d['closedmism'] for d in res)
            print(f"{name} n={n} k={k}: inst={len(res)} with_bad_rel={nb} gen/inst={sum(d['ngen'] for d in res)/len(res):.1f} "
                  f"badrel_tot={sum(d['badrel'] for d in res)} maxmc_hist={dict(sorted(mm.items()))} circ(size:tot/commonport)={ {a:(ci[a],cc[a]) for a in sorted(ci)} } closedmism={cm}",flush=True)
