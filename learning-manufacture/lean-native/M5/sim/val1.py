import sys, time, json, random, itertools
from multiprocessing import Pool
from gadsim import *
import run_new
def Pxa(y): return (dec(y,0)^dec(y,1)^dec(y,2)^(dec(y,3)&dec(y,4)))
def Pmaj(y): return int(sum(dec(y,k) for k in range(5))>=3)
def Pand(y): return int(all(dec(y,k) for k in range(5)))
def Prnd(seed):
    r=random.Random(seed); t=[r.randint(0,1) for _ in range(32)]
    return lambda y: t[y]
PRED={'xa':Pxa,'maj':Pmaj,'and':Pand,'rnd7':Prnd(7)}
def hist(kind, n, x, seed):
    r=random.Random(seed)
    if kind=='honest': return honest(n,x)
    pairs=[]
    for i in range(n):
        v1=x[i]; v2=x[i] if kind=='honest2' else r.randint(0,1)
        pairs+= [('pair',i,v1,0),('pair',i,v2,1)]
    if kind in ('shuffle','shuffleFR'):
        # keep first-before-second per index, interleave randomly
        order=[]; nxt={i:0 for i in range(n)}; left=[i for i in range(n) for _ in range(2)]
        r.shuffle(left)
        for i in left:
            v = x[i] if nxt[i]==0 else pairs[2*i+1][2]
            order.append(('pair',i,v)); nxt[i]+=1
        tail=['E','F','R'] if kind=='shuffleFR' else ['E','R','F']
        return order+tail
    return [p[:3] for p in pairs]+['E','R','F']
def job(cfg):
    n,m=6,1
    S=[cfg['S']]; P=[PRED[cfg['P']]]
    D=run_new.make(clock=cfg.get('clock',False))
    if 'TE' in cfg: run_new.TE.update(cfg['TE'])
    r=random.Random(cfg['seed']); x=[r.randint(0,1) for _ in range(n)]
    G=Gadget(n,m,P,S,D,mode=cfg['mode'],seed=cfg['seed'])
    h=hist(cfg['hist'],n,x,cfg['seed'])
    allbad=[]
    for les in h:
        bad=G.lesson(les)
        allbad+= [(str(les),)+tuple(map(str,b)) for b in bad]
    maxb={}
    for c,k in enumerate(G.N.kinds):
        maxb[k[0]]=max(maxb.get(k[0],0),G.cells[c].b)
    # O timing summary
    osum=[(e['lesson'],[round(a,3) for a in e['arr']],[round(f,3) for f in e['fires']]) for e in G.log if e['cell'][0]=='o' and len(e['arr'])>1]
    return dict(cfg=cfg,bad=allbad[:5],nbad=len(allbad),maxb={k:round(v,3) for k,v in maxb.items()},osum=osum)
if __name__=='__main__':
    modes=['nom','slow','fast','rand',{'r':'fast','ua':'slow','ub':'slow','d':'slow','t':'slow','o':'fast'},
           {'r':'slow','ua':'fast','ub':'fast','d':'fast','t':'fast','o':'slow'}]
    cfgs=[]; s=0
    Ss=[[0,1,2,3,4],[5,3,1,0,2],[2,4,5,1,3]]
    for mi,mode in enumerate(modes):
        for hk in ['honest','adv','shuffle','shuffleFR']:
            s+=1
            cfgs.append(dict(mode=mode,hist=hk,seed=s,S=Ss[s%3],P=list(PRED)[s%4],clock=('clock' in sys.argv)))
    with Pool(4) as pool:
        res=pool.map(job,cfgs)
    out=open(sys.argv[1],'w')
    for R in res:
        print(json.dumps(R,default=str),file=out)
        print(R['cfg']['mode'] if isinstance(R['cfg']['mode'],str) else 'mixed', R['cfg']['hist'], R['cfg']['P'], 'nbad',R['nbad'], R['bad'][:2], R['maxb'])
