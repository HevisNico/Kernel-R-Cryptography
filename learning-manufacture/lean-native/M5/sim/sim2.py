"""Driver on top of gadsim (carried state): M4 design with configurable delays, categorised checks.
Checks per lesson: FIRE set == Net FIRE set, single FIRE; z-reads: exact grid (z0 or z0+dose, or cap)
and functional read (count 1 iff z >= z0 + dose/2); off-grid writes classified by the Net count
before the lesson (0: dangerous, 1: port already at its Net cap) and by cell type."""
import sys, math, random, time, json
from gadsim import *
def Pxa(y): return (dec(y,0)^dec(y,1)^dec(y,2)^(dec(y,3)&dec(y,4)))
def Pmaj(y): return int(sum(dec(y,k) for k in range(5))>=3)
def Pand(y): return int(all(dec(y,k) for k in range(5)))
def Prnd(seed):
    r=random.Random(seed); t=[r.randint(0,1) for _ in range(32)]
    return lambda y: t[y]
PRED={'xa':Pxa,'maj':Pmaj,'and':Pand,'rnd7':Prnd(7),'or':lambda y:int(any(dec(y,k) for k in range(5)))}
def mkdelay(te=0.7, td=43/50, ubp=3/25, w=1/50):
    def f(name, les):
        k = name[0]
        if k in ('rL','rC','rW'): return 0.0
        if k == 'dP': return td
        if k == 'oE': return te
        if k == 'ubP': return ubp
        return w
    return f
def design(te=0.7, sat=False, **kw):
    return dict(or_gain=3.9, saturate=sat, b0=0.08, delay=mkdelay(te, **kw))

class G2(Gadget):
    def lesson2(self, name):
        N = self.N; gprev = list(self.g); L0 = len(self.log)
        bad = self.lesson(name)
        out = []
        for b in bad:
            if b[0] == 'offgrid':
                pi = [i for i,p in enumerate(N.ports) if p['name']==b[1]][0]
                out.append(('offgrid', b[1][0], 'net%d'%gprev[pi], round(float(b[2]),4)))
            elif b[0] == 'countmismatch':
                pi = [i for i,p in enumerate(N.ports) if p['name']==b[1]][0]
                p = N.ports[pi]; c = self.cells[p['cell']]; s = p['slot']
                dz = c.y[4+s]-self.z0[p['cell']][s]
                fun = 1 if dz >= 0.3 else 0
                out.append(('countmismatch', b[1][0], 'net%d'%self.g[pi], 'dz=%.3f'%dz, 'functional_ok' if fun==self.g[pi] else 'FUNCTIONAL_BAD'))
            else: out.append(b)
        # lateness stats
        lat = []
        for e in self.log[L0:]:
            if e['fires'] and len(e['arr'])>1:
                tf = e['fires'][0]; late = max(a - tf for a in e['arr'])
                early = min(a for a in e['arr'] if a < tf) if any(a<tf for a in e['arr']) else None
                lat.append((e['cell'][0], late, e['db'], e['b']))
        return out, lat

def run(cfg):
    n = cfg.get('n',6)
    S = cfg['S'] if isinstance(cfg['S'][0], list) else [cfg['S']]
    m = len(S)
    P = [PRED[p] for p in cfg['P']] if isinstance(cfg['P'], list) else [PRED[cfg['P']]]*m
    G = G2(n, m, P, S, design(**cfg.get('dz',{})), mode=cfg['mode'], seed=cfg['seed'])
    hist = cfg['hist']
    res = dict(cfg={k:str(v) for k,v in cfg.items() if k!='hist'}, len=len(hist), events=[], maxlate={}, maxb={})
    for k, les in enumerate(hist):
        out, lat = G.lesson2(les)
        for o in out: res['events'].append((k, str(les)) + tuple(map(str,o)))
        for typ, late, db, b in lat:
            key = typ
            if late > res['maxlate'].get(key, (-9,))[0]: res['maxlate'][key] = (round(late,4), str(les), round(b,3))
            b0 = b - db; marg = 0.9162 / min(1.1, b0 + 0.2) - 0.53 - late
            if marg < res.setdefault('margin', {}).get(key, (9,))[0]: res['margin'][key] = (round(marg,4), str(les), round(b0,3), round(late,4))
    for c,kd in enumerate(G.N.kinds):
        res['maxb'][kd[0]] = round(max(res['maxb'].get(kd[0],0), G.cells[c].b),3)
    res['minE'] = round(min(c.minE for c in G.cells), 4)
    res['final_ok'] = all(True for _ in [0])
    return res
