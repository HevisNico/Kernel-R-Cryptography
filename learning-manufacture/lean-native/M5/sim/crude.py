"""Uniform (P-independent) interval windows, M4-style, for a design: what a certificate of the
form TimingL Lambda can give. Prints the spans that the late allowance must cover."""
from consts import *
E1,E2=1.816,1.828; c_lo,c_hi=4*(1-EPS),4*(1+EPS)
def LQ(g,j): return min(g*(1-EPS)*E1**j,c_lo)
def UQ(g,j): return min(g*(1+EPS)*E2**j,c_hi)
def race(les):
    if les=='pair': G=(min(LQ(.43,1)+LQ(1,1),LQ(.43,0)+LQ(1,1),LQ(1,1)), UQ(.43,1)+UQ(1,1))
    if les=='E': G=(LQ(.43,1)+LQ(1,0), UQ(.43,1)+UQ(1,0))
    if les=='F': G=(LQ(1,1),UQ(1,1))
    return (Llo(G[1]),Lhi(G[0]))
def analyse(D, les, verbose=False):
    w=D['w']; sat=D['sat']; g1lo=c_lo if sat else 3.9*(1-EPS); g1hi=c_hi if sat else 3.9*(1+EPS)
    out={}; R=race(les); out['race']=R
    n3=3 if les!='pair' or not D['distinct'] else 1
    ua=(R[0]+w+Llo(n3*g1hi),R[1]+w+Lhi(g1lo)); out['ua']=ua
    A=(min(R[0]+D['ubP'],ua[0]+w),max(R[1]+D['ubP'],ua[1]+w)); out['ub_in']=A
    ub=(A[0]+Llo(n3*g1hi),A[1]+Lhi(g1lo)); out['ub']=ub
    Q=(ub[0]+w,ub[1]+w)
    if les=='E':
        td=D['td']; lo=min(td,Q[0])+Llo(UQ(1.2,1)+UQ(1.2,0)); hi=Q[1]+Lhi(LQ(1.2,1))
        out['D_span']=max(td,Q[1])-min(td,Q[0])
    else:
        lo=Q[0]+Llo(UQ(1.2,1)); hi=Q[1]+Lhi(LQ(1.2,1))
    Dw=(lo,hi); out['D']=Dw; A=(Dw[0]+w,Dw[1]+w)
    for lev in [4,3,2,1,0]:
        out['t%d_span'%lev]=A[1]-A[0]
        t=(A[0]+Llo(2*g1hi),A[1]+Lhi(g1lo)); A=(t[0]+w,t[1]+w)
    out['roots']=A; te=D['te']
    arr=[te,A[0],A[1]]
    out['O_span']=max(arr)-min(arr)
    out['O_H1']=min(arr)+1.2-(te+Lhi(LQ(1.2,1)))     # leader oE
    out['O_lo']=Llo(UQ(1.2,1)+2*UQ(1.2,0))
    return out
M4D=dict(w=0.02,sat=False,distinct=False,ubP=0.12,td=0.86,te=0.7)
NEWD=dict(w=0.02,sat=True,distinct=True,ubP=0.235,td=0.80,te=2.45)
for name,D in [('M4',M4D),('new',NEWD)]:
    for les in ['pair','E','F']:
        o=analyse(D,les)
        need=o['O_span']-o['O_lo']
        print(name,les,'race',tuple(round(x,3) for x in o['race']),'roots',tuple(round(x,3) for x in o['roots']),
              'O span %.3f'%o['O_span'],'-> late allowance needed at O %.3f'%need,'(H1 slack %.3f)'%o['O_H1'],
              'tree root-level child span %.3f'%o['t0_span'])
print('lamL(b):',{b:round(lamL(b),3) for b in [0.1,0.28,0.48,0.68,0.78,0.88,1.1]})
