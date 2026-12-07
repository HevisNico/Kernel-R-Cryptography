"""Sampled validation of a design in a box (nominal + 600 uniform + 200 corners of all 41 constants),
closed-form engine (ana.py).  M1 slacks over the reachable grid x subsets x skews x b; per-device M2 margin;
M4 depth-4 chain with every AND cell drawn independently from the sampled devices (t4b style, worst over them)."""
import sys, math, json, itertools, numpy as np
from multiprocessing import Pool
from pcell import keys, perturb, hfun
from ana import aux_times, fire_time, Gstar, dose
from t1_ana import sample
from design import DESIGNS, learning_cell, and_cell
MU = 1/8000; KEYS = keys()
def pats(n, dl):
    if n == 1 or dl == 0: return [tuple([0.0]*n)]
    if n == 2: return [(0, dl), (dl, 0)]
    return sorted(set(itertools.permutations((0, 0, dl))) | set(itertools.permutations((0, dl/2, dl))) | set(itertools.permutations((0, dl, dl))))
def reach(P, n):
    """reachable dose states under all lesson words at this device (fires stop dosing), with levels."""
    G_ = Gstar(P); subsets = [S for m in range(1, n+1) for S in itertools.combinations(range(n), m)]
    lvl = lambda i, k: min(P['g0'][i]*math.exp(k*dose(P, i)), P['C'][i])
    k0 = tuple([0]*n); seen = {k0}; st = [k0]; table = {}
    while st:
        k = st.pop()
        for S in subsets:
            G = sum(lvl(i, k[i]) for i in S); table[(k, S)] = G
            if G < G_:
                k2 = tuple(k[i]+1 if (i in S and lvl(i, k[i]) < P['C'][i]) else k[i] for i in range(n))
                if k2 not in seen and max(k2) <= 6: seen.add(k2); st.append(k2)
    return table, G_, lvl
def eval_point(args):
    name, e = args; D = DESIGNS[name]; n = D['nports']
    P = perturb(learning_cell(name), e); table, G_, lvl = reach(P, n)
    w = dict(errstart_minus_pulseend=1e9, F_minus_markend=1e9, errstart_minus_F=1e9, reopen_minus_errend=1e9, F_minus_arrival=1e9, auxend_minus_pulseend=1e9)
    where = {}; m2 = 1e9; lats = []; outcomes = {}
    AT = [aux_times(P, i) for i in range(3)]
    for (k, S), G in table.items():
        m2 = min(m2, abs(G/G_ - 1)); outcomes[str((k, S))] = int(G >= G_)
        gs = [lvl(i, k[i]) for i in S]
        for dl in D['skews']:
            for offs in pats(len(S), dl):
                F, _ = fire_time(P, gs, list(offs))
                for i, s in zip(S, offs):
                    v2 = s + AT[i][2] - (1.0 + max(offs))   # ERROR must not start while a pulse of the lesson is active
                    if v2 < w['errstart_minus_pulseend']: w['errstart_minus_pulseend'] = v2; where['errstart_minus_pulseend'] = (k, S, offs)
                    v = AT[i][3] - 1.0
                    if v < w['auxend_minus_pulseend']: w['auxend_minus_pulseend'] = v; where['auxend_minus_pulseend'] = (k, S, offs)
                if F is None: continue
                if dl == 0: lats.append(F)
                else: lats.append(F - min(offs))
                for i, s in zip(S, offs):
                    u0, me, es, ee = AT[i]
                    for b in (0.07, 0.1, P['bmax']):
                        R = F + math.log(P['q_fire']/P['q_fast'])/P['a'] + math.log(P['q_fast']/P['q_reopen'])/b
                        for kk, v in (('F_minus_markend', F - (s+me)), ('errstart_minus_F', (s+es) - F),
                                      ('reopen_minus_errend', R - (s+ee)), ('F_minus_arrival', F - s)):
                            if v < w[kk]: w[kk] = v; where[kk] = (k, S, offs, b)
    return dict(worst=w, where={k_: str(v) for k_, v in where.items()}, m2=m2, lat=(min(lats), max(lats)) if lats else (float('inf'), float('-inf')), outcomes=outcomes)
def and_dev(args):
    name, e, lo, hi, nd = args; P = perturb(and_cell(name), e); G_ = Gstar(P); thr = P['q_fire'] - P['r']; S = hi - lo
    h1 = hfun(1, P['a'], P['kappa'])
    gmax = [max(P['g0'][i], min(P['g0'][i]*math.exp(dose(P, i)), P['C'][i])) for i in range(2)]   # creep if C > g0
    gmin = [P['g0'][i] for i in range(2)]
    single = min(thr/(g*h1) - 1 for g in gmax)
    t = np.linspace(0, S + 1.5, 6001)
    from ana import Hvec
    peak = min((gmin[0]*Hvec(t, P['a'], P['kappa']) + gmin[1]*Hvec(t - S, P['a'], P['kappa'])).max(),
               (gmin[1]*Hvec(t, P['a'], P['kappa']) + gmin[0]*Hvec(t - S, P['a'], P['kappa'])).max())
    both = peak/thr - 1
    F0, _ = fire_time(P, gmax, [0.0, 0.0]); tmin = lo + F0; tmax = -1e9
    for d in np.linspace(0, S, nd):
        for g in (gmin, gmin[::-1]):
            F, _ = fire_time(P, g, [0.0, d])
            if F is None: return dict(single=single, both=both, tmin=tmin, tmax=None)
            tmax = max(tmax, hi - d + F)
    return dict(single=single, both=both, tmin=tmin, tmax=tmax)
if __name__ == "__main__":
    name = sys.argv[1]; eps = float(sys.argv[2]); nr = 600; nv = 200
    pts = [{}] + sample(eps, nr, 1) + sample(eps, nv, 2, vertex=True); tags = ['nominal'] + ['rand']*nr + ['vertex']*nv
    with Pool(4) as pool:
        res = pool.map(eval_point, [(name, p) for p in pts], chunksize=8)
        nomtab = res[0]['outcomes']
        flips = sum(any(k in r['outcomes'] and r['outcomes'][k] != v for k, v in nomtab.items()) for r in res)
        lo = min(r['lat'][0] for r in res); hi = max(r['lat'][1] for r in res)
        out = dict(design=name, eps=eps, layers=[dict(layer=1, lo=lo, hi=hi)])
        print(f"design {name}, box +-{eps*100:.2f}%  ({len(pts)} points)")
        for kk in ['F_minus_markend', 'errstart_minus_F', 'reopen_minus_errend', 'F_minus_arrival', 'auxend_minus_pulseend', 'errstart_minus_pulseend']:
            vals = [r['worst'][kk] for r in res]; j = int(np.argmin(vals))
            print(f"  M1 {kk:22s} min {min(vals):+.5f}  (#points < 0: {sum(v < 0 for v in vals)})  at {tags[j]} #{j} {res[j]['where'].get(kk)}")
            out[kk] = dict(min=min(vals), argmin=j, nneg=int(sum(v < 0 for v in vals)))
        m2s = [r['m2'] for r in res]; j = int(np.argmin(m2s))
        print(f"  M2 per-device margin min {min(m2s):.6f} (need >= {MU:.6f}; #points below: {sum(m < MU for m in m2s)}) at #{j}; points whose outcome table differs from nominal: {flips}")
        out['M2'] = dict(min=min(m2s), argmin=j, nbelow=int(sum(m < MU for m in m2s)), table_flips=int(flips))
        print(f"  M4 layer 1 latency range [{lo:.4f},{hi:.4f}] spread {hi-lo:.4f}")
        worst4 = 1e9
        for L in (2, 3, 4):
            ar = pool.map(and_dev, [(name, p, lo, hi, 25) for p in pts], chunksize=8)
            sm = min(a['single'] for a in ar); bm = min(a['both'] for a in ar)
            js = int(np.argmin([a['single'] for a in ar])); jb = int(np.argmin([a['both'] for a in ar]))
            worst4 = min(worst4, sm, bm)
            if any(a['tmax'] is None for a in ar):
                print(f"  M4 layer {L}: input spread {hi-lo:.4f}: a coincident pair stays SILENT at some device"); worst4 = -1
                out['layers'].append(dict(layer=L, Sin=hi-lo, single=sm, both=bm, fail=True)); break
            lo2 = min(a['tmin'] for a in ar); hi2 = max(a['tmax'] for a in ar)
            print(f"  M4 layer {L}: input spread {hi-lo:.4f}: single-input margin {sm:+.5f} (#{js}), both-input margin {bm:+.5f} (#{jb}); output [{lo2:.4f},{hi2:.4f}]")
            out['layers'].append(dict(layer=L, Sin=hi-lo, single=sm, both=bm, single_at=js, both_at=jb, lo=lo2, hi=hi2))
            lo, hi = lo2, hi2
        m1ok = all(out[k]['nneg'] == 0 for k in ['F_minus_markend', 'errstart_minus_F', 'reopen_minus_errend', 'F_minus_arrival', 'auxend_minus_pulseend', 'errstart_minus_pulseend'])
        # a (state, subset) whose outcome differs between two devices has, by continuity on the segment joining them
        # (the box is convex), a device with G = G* exactly: per-device margin 0 somewhere in the box.
        m2ok = out['M2']['nbelow'] == 0 and flips == 0
        print(f"  VERDICT: M1 {'holds' if m1ok else 'FAILS'}; M2 per-device {'holds' if m2ok else 'FAILS (sampled margins' + (' ok' if out['M2']['nbelow'] == 0 else ' violated') + ', but outcome flips => zero-margin devices in the box)'}; M4 depth 4 {'holds' if worst4 >= MU else 'FAILS'} (worst {worst4:+.5f})")
        out['worst4'] = worst4; out['pts'] = [{f"{k[0]}{'' if k[1] is None else k[1]}": v for k, v in p.items()} for p in pts]
        json.dump(out, open(f"val_{name}_{eps}.json", "w"), default=float)
