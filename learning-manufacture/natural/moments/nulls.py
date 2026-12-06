"""Natural vs planted nulls on the same W: count exact covers with DLX.
null U : P kept, decoys = M uniform distinct triples inside W (not in P).
null D : P kept, decoys = natural decoys after degree-preserving random switchings (keeps every port's decoy degree).
Usage: nulls.py n c reps cap tlim out"""
import sys, json, random, subprocess, math
from nat import instance
from fin import E_cfg_terms, E_ann_terms, lse
DLX='./dlx'
def count(N,trip,cap,tlim):
    inp=f"{N} {len(trip)}\n"+"".join(f"{a} {b} {c}\n" for a,b,c in trip)
    r=subprocess.run([DLX,str(cap),str(tlim)],input=inp,capture_output=True,text=True)
    end=r.stdout.strip().split("\n")[-1].split(); return int(end[1]),end[2]=='1'
def switch(dec,Pset,rng,steps):
    dec=[list(t) for t in dec]; S=set(tuple(sorted(t)) for t in dec)
    for _ in range(steps):
        i,j=rng.randrange(len(dec)),rng.randrange(len(dec))
        if i==j: continue
        a,b=rng.randrange(3),rng.randrange(3)
        t1=dec[i][:]; t2=dec[j][:]; t1[a],t2[b]=t2[b],t1[a]
        if len(set(t1))<3 or len(set(t2))<3: continue
        k1=tuple(sorted(t1)); k2=tuple(sorted(t2))
        if k1 in S or k2 in S or k1 in Pset or k2 in Pset or k1==k2: continue
        S.discard(tuple(sorted(dec[i]))); S.discard(tuple(sorted(dec[j]))); S.add(k1); S.add(k2)
        dec[i]=t1; dec[j]=t2
    return [tuple(sorted(t)) for t in dec]
def run(args):
    n,c,seed,cap,tlim=args
    L,P,W,ins,dec=instance(n,c,seed)
    Wl=sorted(W); idx={v:i for i,v in enumerate(Wl)}; N=len(Wl)
    Pt=[tuple(sorted(idx[v] for v in L[j])) for j in P]; Pset=set(Pt)
    Dn=[tuple(sorted(idx[v] for v in L[j])) for j in dec]; M=len(Dn)
    rng=random.Random(seed*7+1)
    out=dict(n=n,c=c,seed=seed,N=N,M=M)
    out['nat']=count(N,Pt+Dn,cap,tlim)
    S=set()
    while len(S)<M:
        t=tuple(sorted(rng.sample(range(N),3)))
        if t not in Pset: S.add(t)
    out['U']=count(N,Pt+sorted(S),cap,tlim)
    Ds=switch(Dn,Pset,rng,30*M)
    out['D']=count(N,Pt+Ds,cap,tlim)
    # also "P-shuffle": keep decoys, re-draw P as a uniform partition of W not colliding with decoys -> tests P-decoy correlation
    for _ in range(100):
        perm=list(range(N)); rng.shuffle(perm); Pr=[tuple(sorted(perm[3*i:3*i+3])) for i in range(N//3)]
        if not (set(Pr)&set(Dn)): break
    out['Pr']=count(N,Pr+Dn,cap,tlim)
    return out
if __name__=="__main__":
    from multiprocessing import Pool
    n=int(sys.argv[1]); c=float(sys.argv[2]); reps=int(sys.argv[3]); cap=int(sys.argv[4]); tl=float(sys.argv[5])
    jobs=[(n,c,555000+1000*int(10*c)+7*n+i,cap,tl) for i in range(reps)]
    with Pool(3) as pool, open(sys.argv[6],'a') as f:
        for r in pool.imap_unordered(run,jobs): f.write(json.dumps(r)+"\n"); f.flush()
