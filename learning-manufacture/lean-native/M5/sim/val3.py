import sys, json, random
from multiprocessing import Pool
from sim2 import *
def H(kind, n, x, r):
    if kind == 'honest': return honest(n, x)
    if kind == 'adv':      # second letters random, pairs in order
        h = []
        for i in range(n): h += [('pair',i,x[i]), ('pair',i,r.randint(0,1))]
        return h + ['E','R','F']
    if kind in ('shuffle','shuffleFR'):
        left = [i for i in range(n) for _ in range(2)]; r.shuffle(left); seen=set(); h=[]
        for i in left:
            h.append(('pair', i, x[i] if i not in seen else r.randint(0,1))); seen.add(i)
        return h + (['E','F','R'] if kind=='shuffleFR' else ['E','R','F'])
    if kind == 'long':      # unbounded admissible: repeated pairs, E, R, F in any order after E
        left = [i for i in range(n) for _ in range(2)] + [r.randrange(n) for _ in range(4)]
        r.shuffle(left); seen=set(); h=[]
        for i in left:
            h.append(('pair', i, x[i] if i not in seen else r.randint(0,1))); seen.add(i)
        h.append('E')
        for _ in range(28):
            u = r.random()
            h.append(('pair', r.randrange(n), r.randint(0,1)) if u < 0.5 else r.choice(['E','R','F']))
        return h + ['R','F']
def job(cfg):
    r = random.Random(cfg['seed']); n = cfg.get('n',6)
    x = [r.randint(0,1) for _ in range(n)]
    cfg = dict(cfg); cfg['hist'] = H(cfg['hk'], n, x, r)
    try:
        R = run(cfg)
    except Exception as e:
        return dict(cfg={k:str(v) for k,v in cfg.items() if k!='hist'}, error=repr(e))
    R['x'] = x
    R['nfun'] = sum(1 for e in R['events'] if 'FUNCTIONAL_BAD' in e or e[2] in ('firemismatch','multifire','noquiesce'))
    R['noff0'] = sum(1 for e in R['events'] if e[2]=='offgrid' and e[4]=='net0')
    R['noff1'] = sum(1 for e in R['events'] if e[2]=='offgrid' and e[4]=='net1')
    return R
if __name__ == '__main__':
    dz = json.loads(sys.argv[1]); out = sys.argv[2]; which = sys.argv[3] if len(sys.argv)>3 else 'short'
    modes = ['nom','slow','fast','rand',{'r':'fast','ua':'slow','ub':'slow','d':'slow','t':'slow','o':'fast'},
             {'r':'slow','ua':'fast','ub':'fast','d':'fast','t':'fast','o':'slow'}]
    Ss = [[0,1,2,3,4],[5,3,1,0,2],[2,4,5,1,3],[0,0,1,2,3]]
    Ps = json.loads(sys.argv[4]) if len(sys.argv)>4 else ['xa','maj','and','rnd7','or']
    cfgs = []; s = 1000 if which=='long' else 0
    hks = ['long'] if which=='long' else ['honest','adv','shuffle','shuffleFR']
    for mi, mode in enumerate(modes):
        for hk in hks:
            for rep in range(2 if which=='long' else 1):
                s += 1
                cfgs.append(dict(mode=mode, hk=hk, seed=s, S=Ss[s%4], P=Ps[s%len(Ps)], dz=dz))
    with Pool(4) as pool: res = pool.map(job, cfgs)
    with open(out,'w') as f:
        for R in res: print(json.dumps(R, default=str), file=f)
    for R in res:
        c = R['cfg']
        if 'error' in R: print('ERROR', c, R['error']); continue
        print(str(c['mode'])[:10], c['hk'], c['P'], c['S'], 'len', R['len'], 'FUN', R['nfun'], 'off0', R['noff0'], 'off1', R['noff1'], 'maxb', R['maxb'], 'margin', {k: v[0] for k, v in R.get('margin', {}).items()}, [e for e in R['events'] if e[2]!='offgrid'][:2])
