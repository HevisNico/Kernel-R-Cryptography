import sys, json, random
from multiprocessing import Pool
from sim2 import *
from val3 import H
def job(cfg):
    r = random.Random(cfg['seed']); n = cfg['n']
    x = [r.randint(0,1) for _ in range(n)]
    cfg = dict(cfg); cfg['hist'] = H(cfg['hk'], n, x, r)
    R = run(cfg); R['x'] = x
    R['nfun'] = sum(1 for e in R['events'] if 'FUNCTIONAL_BAD' in e or e[2] in ('firemismatch','multifire','noquiesce'))
    R['noff'] = sum(1 for e in R['events'] if e[2]=='offgrid')
    return R
if __name__ == '__main__':
    out = sys.argv[1]
    modes = ['nom','slow','fast',{'r':'fast','ua':'slow','ub':'slow','d':'slow','t':'slow','o':'fast'},
             {'r':'slow','ua':'fast','ub':'fast','d':'fast','t':'fast','o':'slow'},'rand']
    cfgs = []; s = 5000
    for mode in modes:
        for hk in ['honest','shuffleFR']:
            s += 1; r = random.Random(s)
            S = [[r.randrange(8) for _ in range(5)] for _ in range(2)]
            P = [r.choice(['xa','maj','and','rnd7','or']) for _ in range(2)]
            cfgs.append(dict(n=8, mode=mode, hk=hk, seed=s, S=S, P=P, dz=dict(te=2.45)))
    with Pool(4) as pool: res = pool.map(job, cfgs)
    with open(out,'w') as f:
        for R in res: print(json.dumps(R, default=str), file=f)
    for R in res:
        c = R['cfg']; print(str(c['mode'])[:10], c['hk'], c['P'], c['S'], 'len', R['len'], 'FUN', R['nfun'], 'off', R['noff'], 'minE', R['minE'], 'maxb', R['maxb'], 'margin', {k: v[0] for k, v in R.get('margin', {}).items()})
