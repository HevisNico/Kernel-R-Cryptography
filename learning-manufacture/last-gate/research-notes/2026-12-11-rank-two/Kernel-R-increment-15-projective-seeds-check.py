"""Exact lower-bound tree recursion and finite tests for projective trajectory seeds.
Standard library only.  Permutations compose rightmost first.
The finite tests supply correct hints; they do not solve the public-only search.
"""
from collections import deque, Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import comb
from random import Random
import argparse, json

POINTS = frozenset(range(5))
SIZES = (0, 1, 2, 5)
SUBSETS = [[frozenset(c) for c in combinations(range(5), k)] for k in range(6)]
SCALE = 10**40


def close(A):
    return POINTS if len(A) >= 3 else A


def seeded_kernel():
    K = {}
    for i in SIZES:
        for j in SIZES:
            counts = [0]*6
            for A in SUBSETS[i]:
                for B in SUBSETS[j]:
                    counts[len(close(A | {0}) & close(B | {0}))] += 1
            K[i,j] = tuple(Fraction(x, comb(5,i)*comb(5,j)) for x in counts)
            assert sum(K[i,j]) == 1
    return K

K = seeded_kernel()


def conv(a, b, union=False):
    """Integer lower bounds with common denominator SCALE; round DOWN."""
    c = [Fraction(0)]*6
    for i,p in enumerate(a):
        if not p: continue
        for j,q in enumerate(b):
            if not q: continue
            for k in range(max(0,i+j-5), min(i,j)+1):
                z = i+j-k if union else k
                c[z] += Fraction(p*q*comb(i,k)*comb(5-i,j-k), comb(5,j)*SCALE)
    return [int(x) for x in c]


def saturate(a):
    return [a[0], a[1], a[2], 0, 0, sum(a[3:])]


def vertex_step(d, rate, degree=3):
    e = conv(d,d)
    p = [int((1-rate)*SCALE), int(rate*SCALE),0,0,0,0]
    for _ in range(degree): p = conv(p,e,True)
    return saturate(p)


def line_step(d, rate, degree=3):
    e = conv(d,d)
    seeded = [Fraction(0)]*6
    for (i,j), probs in K.items():
        for k,r in enumerate(probs):
            seeded[k] += Fraction(d[i]*d[j], SCALE)*r
    e = [int((1-rate)*x + rate*y) for x,y in zip(e,seeded)]
    p = [SCALE,0,0,0,0,0]
    for _ in range(degree): p = conv(p,e,True)
    return saturate(p)


def certificates():
    results = {}
    rate = Fraction(12,25)
    d = [int((1-rate)*SCALE),int(rate*SCALE),0,0,0,0]
    for i in range(1,17): d = vertex_step(d,rate)
    assert d[5] > 9*SCALE//10
    results['vertex_0.48_round_16_lower'] = str(Fraction(d[5],SCALE))
    print('vertex rate 0.48, round 16, lower bound', float(Fraction(d[5],SCALE)))
    rate = Fraction(7,50)
    d = [SCALE,0,0,0,0,0]
    for i in range(1,30): d = line_step(d,rate)
    assert d[5] > 9*SCALE//10
    results['line_0.14_round_29_lower'] = str(Fraction(d[5],SCALE))
    print('line rate 0.14, round 29, lower bound', float(Fraction(d[5],SCALE)))
    return results


G = [p for p in permutations(range(5)) if sum(p[i]>p[j] for i in range(5) for j in range(i+1,5))%2==0]
GSET = set(G)

def compose(a,b): return tuple(a[b[i]] for i in range(5))

TRIPLES = {}
for g in G:
    for xs in combinations(range(5),3):
        key = (xs,tuple(g[x] for x in xs))
        assert key not in TRIPLES
        TRIPLES[key]=g
assert len(TRIPLES)==600


def host(n,rng):
    while True:
        slots=list(range(n))*4; rng.shuffle(slots)
        H=[tuple(slots[i:i+3]) for i in range(0,len(slots),3)]
        if all(len(set(e))==3 for e in H) and len({frozenset(e) for e in H})==len(H): return H


def public(H,W):
    return [compose(W[a],compose(W[b],W[c])) for a,b,c in H]


def decode(H,Y,n,hints):
    """Return number fully known and a verified witness if complete; -1 on contradiction."""
    adj=[[] for _ in range(n)]
    for j,e in enumerate(H):
        for v in e: adj[v].append(j)
    f=[[-1]*5 for _ in range(n)]; inv=[[-1]*5 for _ in range(n)]
    Q=deque(); queued=[False]*len(H)
    def push(j):
        if not queued[j]: queued[j]=True; Q.append(j)
    def add(v,x,y):
        if f[v][x]==y: return True
        if f[v][x]!=-1 or inv[v][y]!=-1: return False
        f[v][x]=y;inv[v][y]=x
        known=tuple(i for i in range(5) if f[v][i]!=-1)
        if len(known)==3:
            g=TRIPLES[(known,tuple(f[v][i] for i in known))]
            f[v]=list(g)
            inv[v]=[g.index(i) for i in range(5)]
        for j in adj[v]:push(j)
        return True
    for v,x,y in hints:
        if not add(v,x,y):return -1,None
    while Q:
        j=Q.popleft();queued[j]=False
        a,b,c=H[j]
        for x,y in enumerate(Y[j]):
            u=f[c][x]; w=inv[a][y]
            if u!=-1 and w!=-1:
                if not add(b,u,w): return -1,None
            if u!=-1 and f[b][u]!=-1:
                if not add(a,f[b][u],y):return -1,None
            if w!=-1 and inv[b][w]!=-1:
                if not add(c,x,inv[b][w]):return -1,None
    full=sum(-1 not in p for p in f)
    if full==n:
        Z=[tuple(p) for p in f]
        assert all(g in GSET for g in Z)
        if public(H,Z)!=Y:return -1,None
        return full,Z
    return full,None


def hints_for(H,W,rate,mode,rng):
    hints=[];guesses=0
    if mode=='vertex':
        for v,g in enumerate(W):
            if rng.random()<rate:
                x=rng.randrange(5);hints.append((v,x,g[x]));guesses+=1
    else:
        for a,b,c in H:
            if rng.random()<rate:
                x=rng.randrange(5);u=W[c][x];v=W[b][u];y=W[a][v]
                hints.extend(((c,x,u),(b,u,v),(a,v,y)));guesses+=2
    return hints,guesses


def bench(sizes,trials):
    rows=[]
    for n in sizes:
        for i in range(trials):
            rng=Random(150000+n*100+i)
            H=host(n,rng);W=[rng.choice(G) for _ in range(n)];Y=public(H,W)
            for mode,rate in [('vertex',.48),('line',.14),('line',.15),('line',.18)]:
                sr=Random(15000000+n*10000+i*10+int(rate*100))
                hints,g=hints_for(H,W,rate,mode,sr)
                full,Z=decode(H,Y,n,hints)
                assert full>=0
                if Z is not None:assert Z==W
                rows.append(dict(n=n,trial=i,mode=mode,rate=rate,guesses=g,full=full,success=Z is not None))
        for mode,rate in [('vertex',.48),('line',.14),('line',.15),('line',.18)]:
            a=[r for r in rows if r['n']==n and r['mode']==mode and r['rate']==rate]
            print(n,mode,rate,'success',sum(r['success'] for r in a),'/',len(a),'mean fully recovered',sum(r['full'] for r in a)/(n*len(a)),'mean guesses/n',sum(r['guesses'] for r in a)/(n*len(a)),flush=True)
    return rows

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--sizes',nargs='+',type=int,default=[30,120,600,3000]);p.add_argument('--trials',type=int,default=30);p.add_argument('--out',default='Kernel-R-increment-15-projective-seeds-results.json');args=p.parse_args()
    cert=certificates();data=bench(args.sizes,args.trials)
    with open(args.out,'w') as f:json.dump({'certificates':cert,'runs':data},f,indent=2)
