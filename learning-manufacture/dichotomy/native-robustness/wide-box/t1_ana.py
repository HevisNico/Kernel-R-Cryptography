"""T1 semi-analytic sweep over full reachable gain grid x port subsets x skews x param points."""
import sys, math, json, itertools, numpy as np
from multiprocessing import Pool
from pcell import nominal, keys, perturb
from ana import *

P0 = nominal(); KEYS = keys()

def grid_levels(P, i):
    """reachable z on port i: ln g0 + k*d clipped at ln C; k=0..first capped."""
    z0 = math.log(P['g0'][i]); d = dose(P, i); zc = math.log(P['C'][i]); out = []
    k = 0
    while True:
        z = z0 + k*d
        if z >= zc: out.append((k, zc, True)); break
        out.append((k, z, False)); k += 1
    return out

def skew_patterns(n, dl):
    if n == 1 or dl == 0: return [tuple([0.0]*n)]
    if n == 2: return [(0, dl), (dl, 0)]
    pats = set(itertools.permutations((0, dl/2, dl))) | set(itertools.permutations((0, 0, dl))) | set(itertools.permutations((0, dl, dl)))
    return sorted(pats)

SUBSETS = [S for n in (1,2,3) for S in itertools.combinations(range(3), n)]

def eval_point(args):
    eps, bvals, skews = args
    P = perturb(P0, eps)
    lv = [grid_levels(P, i) for i in range(3)]
    worst = dict(F_minus_markend=1e9, errstart_minus_F=1e9, R_minus_errend=1e9, F_minus_arrival=1e9, auxend_minus_pulseend=1e9)
    where = {}
    nfire = nsil = 0
    for S in SUBSETS:
        for combo in itertools.product(*[lv[i] for i in S]):
            gs = [math.exp(c[1]) for c in combo]
            for dl in skews:
                for offs in skew_patterns(len(S), dl):
                    for b in bvals:
                        r = predict(P, S, gs, offs, P['bmax'] if b < 0 else b)
                        a_ = min(r['auxend_minus_pulseend'])
                        if a_ < worst['auxend_minus_pulseend']: worst['auxend_minus_pulseend'] = a_
                        if r['F'] is None: nsil += 1; continue
                        nfire += 1
                        for i, sl in r['slack'].items():
                            for kk, v in sl.items():
                                if v < worst[kk]:
                                    worst[kk] = v; where[kk] = dict(S=S, k=[c[0] for c in combo], capped=[c[2] for c in combo], offs=offs, b=b, port=i, F=r['F'])
    return dict(worst=worst, where=where, nfire=nfire, nsil=nsil, levels=[[(c[0], round(c[1], 5), c[2]) for c in l] for l in lv])

def sample(eps, n, seed, vertex=False):
    rng = np.random.default_rng(seed); out = []
    for _ in range(n):
        if vertex: v = rng.choice([-eps, eps], size=len(KEYS))
        else: v = rng.uniform(-eps, eps, size=len(KEYS))
        out.append({k: float(x) for k, x in zip(KEYS, v)})
    return out

if __name__ == "__main__":
    which = sys.argv[1]  # '0.003' or '0.1'
    eps = float(which); nr = int(sys.argv[2]); nv = int(sys.argv[3])
    bvals = [0.1, -1] if eps > 0.01 else [0.07, 0.1, -1]
    skews = [0.0, 1e-3, 1e-2]
    pts = [{}] + sample(eps, nr, 1) + sample(eps, nv, 2, vertex=True)
    tags = ['nominal'] + ['rand']*nr + ['vertex']*nv
    with Pool(3) as pool:
        res = pool.map(eval_point, [(e, bvals, skews) for e in pts], chunksize=4)
    out = []
    for t, e, r in zip(tags, pts, res):
        r['tag'] = t; r['eps'] = {f"{k[0]}{'' if k[1] is None else k[1]}": v for k, v in e.items()}; out.append(r)
    json.dump(out, open(f"t1_ana_{which}.json", "w"))
    for kk in ['F_minus_markend', 'errstart_minus_F', 'R_minus_errend', 'F_minus_arrival', 'auxend_minus_pulseend']:
        vals = [r['worst'][kk] for r in out]; j = int(np.argmin(vals))
        print(kk, "min", round(min(vals), 6), "at", out[j]['tag'], out[j]['where'].get(kk))
