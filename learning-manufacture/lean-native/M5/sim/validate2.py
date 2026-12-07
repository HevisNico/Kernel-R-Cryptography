import sys, json, random
from multiprocessing import Pool
from gadsim import *
import run_new, slacks as SL
from val1 import PRED, hist
def longhist(n, x, seed, reps=3):
    r=random.Random(seed); h=honest(n,x)[:-3]
    h=h+['E']
    for _ in range(reps):
        extra=[('pair',i,r.randint(0,1)) for i in range(n)]; r.shuffle(extra)
        h+=extra+[r.choice(['E','F','R','F'])]
    return h+['R','F','E','F']
def job(cfg):
    n,m=6,1
    if 'TE' in cfg: run_new.TE.update(cfg['TE'])
    S=[cfg['S']]; P=[PRED[cfg['P']]]; D=run_new.make(clock=cfg.get('clock',False))
    r=random.Random(cfg['seed']); x=[r.randint(0,1) for _ in range(n)]
    G=Gadget(n,m,P,S,D,mode=cfg['mode'],seed=cfg['seed'])
    h=longhist(n,x,cfg['seed'],cfg.get('reps',3)) if cfg['hist']=='long' else hist(cfg['hist'],n,x,cfg['seed'])
    allbad=[]
    for les in h: allbad+=[(str(les),)+tuple(map(str,b)) for b in G.lesson(les)]
    maxb={}
    for c,k in enumerate(G.N.kinds): maxb[k[0]]=round(max(maxb.get(k[0],0),G.cells[c].b),3)
    band=dict(r=0.0801,ua=1.1,ub=1.1,d=1.1,t=1.1,o=cfg.get('bandO',0.7801))
    sl=SL.slacks(G.log,band)
    worst={}
    for (lt,k),v in sl.items():
        worst['%s/%s'%(lt,k)]=(round(v['early'],3),round(v['late'],3),v['knock'])
    return dict(cfg={k:str(v) for k,v in cfg.items()},nbad=len(allbad),bad=allbad,maxb=maxb,worst=worst,len=len(h))
if __name__=='__main__':
    which=sys.argv[1]
    modes=['nom','slow','fast',{'r':'fast','ua':'slow','ub':'slow','d':'slow','t':'slow','o':'fast'},
           {'r':'slow','ua':'fast','ub':'fast','d':'fast','t':'fast','o':'slow'}]
    Ss=[[0,1,2,3,4],[5,3,1,0,2],[2,4,5,1,3]]
    cfgs=[]; s=100
    if which=='long':
        for mode in modes:
            for P in ['xa','and']:
                s+=1; cfgs.append(dict(mode=mode,hist='long',seed=s,S=Ss[s%3],P=P,bandO=1.1,reps=3))
    else:
        for te in [2.30,2.45,2.60]:
            for mode in modes:
                for P in ['and','maj']:
                    s+=1; cfgs.append(dict(mode=mode,hist=['honest','shuffleFR','adv'][s%3],seed=s,S=Ss[s%3],P=P,TE={'pair':te,'E':te,'F':te}))
    with Pool(4) as pool: res=pool.map(job,cfgs)
    with open('val2_%s.jsonl'%which,'w') as f:
        for R in res: print(json.dumps(R),file=f)
    for R in res:
        c=R['cfg']; print(c['mode'][:12],c['hist'],c['P'],c.get('TE',''),'len',R['len'],'nbad',R['nbad'],R['bad'][:1],R['maxb']['o'],R['maxb']['t'])
