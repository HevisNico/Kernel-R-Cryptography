# Explicit family for t=2 (rules a, x, b2 with all doses 1, b3): cycle of length L plus an isolated lesson Y
# (unreachable, count-consistent, blocked) versus a path S' with the same final state (reachable).
from common import *
import sys
def family(L):
    c=list(range(L)); x=list(range(L,2*L)); y=[2*L,2*L+1,2*L+2]
    T=[tuple(sorted((c[i],c[(i+1)%L],x[i]))) for i in range(L)]
    Y=tuple(y); Q0=tuple(sorted((c[0],y[0],y[1]))); QL=tuple(sorted((c[L-1],x[L-1],y[2])))
    return 2*L+3, T+[Y,Q0,QL]
for L in range(3,7):
    n,Ls=family(L)
    for name in ('a_t2C2','x_t2C3','b3_t2C2_freedose12','b2_t2C2_fixeddose12'):
        mode,t,C,s=RULES[name]
        if mode==2 and len(Ls)>11: continue
        D=[1]*len(Ls)
        import os; os.environ['TARGET']=str(L+1); os.environ['GAMMA']='1'
        out=run_oc(fmt(n,len(Ls),mode,t,C,L,Ls,D))
        print(name,'L=',L,'n=',n,'k=',len(Ls),[l for l in out.splitlines() if l[0] in 'T'])
# brute-force check for L=3,4 over all orders of the curriculum (rule a): target final state reached? target writer set reached?
import itertools
for L in (3,4):
    n,Ls=family(L); tgt=set(range(L+1))
    g_t=[0]*n
    for i in tgt:
        for p in Ls[i]: g_t[p]+=1
    hitg=0; hitS=0; tot=0
    for perm in itertools.permutations(range(len(Ls))):
        a,g=sim(n,[(i,Ls[i]) for i in perm],2,2,0,[1]*len(Ls)); tot+=1
        if list(g)==g_t:
            hitg+=1
            if {i for i in range(len(Ls)) if a[i]}==tgt: hitS+=1
    print('bruteforce L=',L,'orders',tot,'reaching g',hitg,'with writer set = cycle+Y',hitS)
