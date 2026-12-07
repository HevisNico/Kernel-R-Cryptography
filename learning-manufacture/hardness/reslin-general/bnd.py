"""Respectful (stifled) boundary checker for the Mikša–Nordström condition.
For a set U' of constraints, constraint j in U' contributes iff some forcing set of
P for value y_j (positions whose fixing makes P constant y_j) lies inside the
positions of j whose variable occurs in no other constraint of U'.
|dP(U')| >= delta |U'| for all |U'| <= s  ==>  PC degree > delta s/(2d)  (MN Thm 3.8).
Adversarial search: greedy growth that minimises the boundary, many restarts.
usage: python3 bnd.py PRED n Delta wiring(rand|reg) restarts maxsize seed"""
import sys, random, itertools
from collections import defaultdict
PRED_TT={
 'xorand': lambda z: z[0]^z[1]^z[2]^(z[3]&z[4]),
 'maj5':   lambda z: int(sum(z)>=3),
}
def pred_from_hex(h,k):
    tt=int(h,16); return lambda z: (tt>>sum(b<<i for i,b in enumerate(z)))&1
def forcing_sets(P,k):
    """minimal position sets F such that some assignment to F makes P constant b; per b."""
    res={0:[],1:[]}
    for r in range(0,k+1):
        for F in itertools.combinations(range(k),r):
            O=[i for i in range(k) if i not in F]
            for b in (0,1):
                if any(set(F)>=set(G) for G in res[b]): continue
                for a in itertools.product((0,1),repeat=r):
                    ok=True
                    for c in itertools.product((0,1),repeat=k-r):
                        z=[0]*k
                        for i,v in zip(F,a): z[i]=v
                        for i,v in zip(O,c): z[i]=v
                        if P(z)!=b: ok=False;break
                    if ok: res[b].append(set(F));break
    return res
def wiring(n,m,k,kind,rng):
    if kind=='rand': return [rng.sample(range(n),k) for _ in range(m)]
    # near-regular configuration model, resample scopes with repeated variables
    slots=[v for v in range(n) for _ in range((m*k)//n)]
    while len(slots)<m*k: slots.append(rng.randrange(n))
    while True:
        rng.shuffle(slots); S=[slots[i*k:(i+1)*k] for i in range(m)]
        bad=[i for i,s in enumerate(S) if len(set(s))<k]
        tries=0
        while bad and tries<100000:
            i=bad.pop(); j=rng.randrange(m); p=rng.randrange(k); q=rng.randrange(k)
            S[i][p],S[j][q]=S[j][q],S[i][p]
            if len(set(S[i]))<k: bad.append(i)
            if len(set(S[j]))<k and j not in bad: bad.append(j)
            tries+=1
        if not bad: return S
def boundary(U,S,y,FS,cnt):
    b=0
    for j in U:
        uq={p for p,v in enumerate(S[j]) if cnt[v]==1}
        if any(F<=uq for F in FS[y[j]]): b+=1
    return b
def main():
    pred,n,Delta,kind,R,maxs,seed=sys.argv[1],int(sys.argv[2]),float(sys.argv[3]),sys.argv[4],int(sys.argv[5]),int(sys.argv[6]),int(sys.argv[7])
    if pred in PRED_TT: P=PRED_TT[pred]; k=5
    else: h,k=pred.split(':'); k=int(k); P=pred_from_hex(h,k)
    rng=random.Random(seed); m=int(round(Delta*n))
    S=wiring(n,m,k,kind,rng); y=[rng.randrange(2) for _ in range(m)]
    FS=forcing_sets(P,k)
    occ=defaultdict(list)
    for j,s in enumerate(S):
        for v in s: occ[v].append(j)
    best=defaultdict(lambda:10**9); bestN=defaultdict(lambda:10**9)
    for r in range(R):
        j0=rng.randrange(m); U=[j0]; inU={j0}; cnt=defaultdict(int)
        for v in S[j0]: cnt[v]+=1
        while len(U)<maxs:
            cand={j for v in list(cnt) for j in occ[v] if j not in inU}
            if not cand: break
            cand=list(cand); rng.shuffle(cand); cand=cand[:400]
            sc=[]
            for j in cand:
                for v in S[j]: cnt[v]+=1
                bb=boundary(U+[j],S,y,FS,cnt); nn=sum(1 for v in cnt if cnt[v]>0)
                for v in S[j]: cnt[v]-=1
                sc.append((bb,nn,j))
            bb,nn,j=min(sc)
            U.append(j); inU.add(j)
            for v in S[j]: cnt[v]+=1
            t=len(U); best[t]=min(best[t],bb); bestN[t]=min(bestN[t],nn)
    print(f"pred={pred} k={k} n={n} m={m} wiring={kind} restarts={R}")
    print("forcing sets:",{b:[sorted(F) for F in FS[b]] for b in FS})
    for t in sorted(best):
        if t<=10 or t%10==0: print(f" |U'|={t:4d}  min|dP|={best[t]:4d}  ratio={best[t]/t:.3f}   min|N|/|U'|={bestN[t]/t:.3f}")
if __name__=="__main__": main()
