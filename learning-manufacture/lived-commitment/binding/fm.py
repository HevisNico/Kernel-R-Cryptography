# First moment of switches with m lessons per side (v=3m ports), random L with k=cn lessons.
from math import lgamma, log, exp, comb
def lf(x): return lgamma(x+1)
def logE(n,m,c):
    v=3*m; p=c*n/comb(n,3)
    lpm=lf(v)-m*log(6)-lf(m)       # perfect matchings of v-set into triples
    return (lf(n)-lf(v)-lf(n-v)) + 2*lpm - log(2) + 2*m*log(p)
def mstar(n,c):
    m=2
    while logE(n,m,c)<0 and 3*m<n: m+=1
    return m
if __name__=='__main__':
    print("E[#switches with m=2] (6 ports):")
    for c in [3,4,5,6,8]: print(c,[round(exp(logE(n,2,c)),2) for n in [60,120,180,300,1000]])
    print("smallest m with E>=1, and 3m*/n:")
    for c in [3,4,5,6,8]:
        print(c,[(n,mstar(n,c)) for n in [60,120,300,1000,3000,10**4,10**5,10**6]], round(3*mstar(10**6,c)/1e6,4))
