import numpy as np
from lib import *
def auc(score, lab):
    # P(score_P > score_nonP)
    from scipy.stats import rankdata
    r=rankdata(score); n1=lab.sum(); n0=len(lab)-n1
    return (r[lab].sum()-n1*(n1+1)/2)/(n1*n0)
def features(I):
    degW=np.array([len(x) for x in I.inc])
    degL=np.zeros(I.n)
    for T in I.L:
        for e in T: degL[e]+=1
    les=I.les
    F={}
    F['-sum degW']=-np.array([sum(degW[e] for e in T) for T in les])
    F['-max degW']=-np.array([max(degW[e] for e in T) for T in les])
    F['min degW']=np.array([min(degW[e] for e in T) for T in les])
    conf=[]
    for j,T in enumerate(les):
        s=set()
        for e in T: s.update(I.inc[e])
        conf.append(len(s)-1)
    F['-conflicts']=-np.array(conf)
    F['-sum degL']=-np.array([sum(degL[e] for e in T) for T in I.inside])
    # outside-port lessons touching: count of L-lessons that intersect T and are not inside W
    Wset=set(I.W); out=[0]*len(les)
    touchout={}
    for T in I.L:
        if not set(T)<=Wset:
            for e in T:
                touchout[e]=touchout.get(e,0)+1
    F['+touch-outside']=np.array([sum(touchout.get(e,0) for e in T) for T in I.inside])
    # probability of being uniquely... 1/deg product
    F['sum 1/degW']=np.array([sum(1/degW[e] for e in T) for T in les])
    return F
if __name__=="__main__":
    for ratio in [3,4,5]:
      for n in [120,240,360]:
        acc={}
        for s in range(8):
            I=Inst(n,ratio*n,7000+100*ratio+n+s)
            F=features(I)
            for k,v in F.items(): acc.setdefault(k,[]).append(auc(v,I.isP))
        print(ratio,n,{k:round(float(np.mean(v)),3) for k,v in acc.items()},flush=True)
