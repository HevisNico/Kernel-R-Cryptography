"""Event-exact validation (pcell.py, the parametrised copy of cell.py) at the worst sampled points of a
validate.py run plus random points: learning-cell batch lessons (M1 literally on the simulated state,
G-rule, FIRE date vs closed form) and AND cells at the worst devices (fire at the layer-4 input spread in
both orders, single input silent)."""
import sys, json, math, itertools, numpy as np
from multiprocessing import Pool
from pcell import perturb, Cell, SCAL
from ana import Gstar, dose, fire_time
from design import DESIGNS, learning_cell, and_cell
from validate import reach, pats
def parse(d):
    e = {}
    for k, v in d.items():
        if k in SCAL: e[(k, None)] = v
        else: e[(k[:-1], int(k[-1]))] = v
    return e
def check_learning(args):
    name, eps, tag = args; D = DESIGNS[name]; n = D['nports']
    P = perturb(learning_cell(name), eps); table, G_, lvl = reach(P, n)
    st = dict(tag=tag, runs=0, fires=0, silent=0, viol=[], max_err=0.0, Gmis=0, Ferr=0.0, minE=100.0)
    for (k, S), G in table.items():
        z = [math.log(P['g0'][i]) for i in range(3)]
        for i in range(n): z[i] = math.log(lvl(i, k[i]))
        for dl in D['skews']:
            for offs in pats(len(S), dl):
                for b in (0.07, P['b0'], P['bmax']):
                    c = Cell(P, list(z), b=b)
                    for i, o in sorted(zip(S, offs), key=lambda x: x[1]): c.deliver(i, 1.0 + o)
                    c.quiesce(); st['runs'] += 1; st['minE'] = min(st['minE'], c.minE)
                    dz = c.z - np.array(z); db = c.b - b
                    if dl == 0 and ((len(c.fires) > 0) != (G >= G_)): st['Gmis'] += 1
                    if len(c.fires) == 1:
                        st['fires'] += 1
                        Fa, _ = fire_time(P, [math.exp(z[i]) for i in S], list(offs))
                        st['Ferr'] = max(st['Ferr'], abs(c.fires[0] - 1.0 - Fa)) if Fa is not None else st['Ferr']; st['Fa_none'] = st.get('Fa_none', 0) + (Fa is None); err = max(np.abs(dz).max(), abs(db))
                    elif len(c.fires) == 0:
                        st['silent'] += 1; want = np.zeros(3)
                        for i in S:
                            zc = math.log(P['C'][i]); want[i] = max(0.0, min(dose(P, i), zc - z[i]))
                        err = max(np.abs(dz - want).max(), abs(db))
                    else: err = 99
                    st['max_err'] = max(st['max_err'], err)
                    if err > 1e-6: st['viol'].append(dict(k=k, S=S, offs=offs, b=b, nf=len(c.fires), dz=list(np.round(dz, 5)), db=round(db, 5)))
    return st
def check_and(args):
    name, eps, tag, S = args; P = perturb(and_cell(name), eps); z = [math.log(P['g0'][i]) for i in range(3)]
    r = dict(tag=tag, S=S)
    for order, (i1, i2) in (('0 then 1', (0, 1)), ('1 then 0', (1, 0))):
        c = Cell(P, list(z)); c.deliver(i1, 1.0); c.deliver(i2, 1.0 + S); c.quiesce()
        g = [math.exp(z[i1]), math.exp(z[i2])]; Fa, _ = fire_time(P, g, [0.0, S])
        r[order] = dict(fires=[round(f - 1, 6) for f in c.fires], analytic=None if Fa is None else round(Fa, 6), dz=list(np.round(c.z - np.array(z), 6)))
    for i in (0, 1):
        c = Cell(P, list(z)); c.deliver(i, 1.0); c.quiesce(); r[f'single {i}'] = dict(fires=len(c.fires), dz=list(np.round(c.z - np.array(z), 6)))
    return r
if __name__ == "__main__":
    name, eps = sys.argv[1], sys.argv[2]; V = json.load(open(f"val_{name}_{eps}.json")); pts = V['pts']
    sel = [(0, 'nominal')]
    for kk in ['F_minus_markend', 'errstart_minus_F', 'reopen_minus_errend', 'F_minus_arrival', 'auxend_minus_pulseend', 'errstart_minus_pulseend']:
        sel.append((V[kk]['argmin'], f'worst {kk}'))
    sel.append((V['M2']['argmin'], 'worst M2 margin'))
    rng = np.random.default_rng(5); sel += [(int(j), 'random') for j in rng.choice(len(pts), 4, replace=False)]
    with Pool(4) as pool:
        res = pool.map(check_learning, [(name, parse(pts[j]), f'#{j} {t}') for j, t in sel], chunksize=1)
        print(f"design {name} box +-{float(eps)*100:.2f}%: event-exact learning-cell runs")
        for r in res:
            print(f"  {r['tag']:34s} runs={r['runs']} fires={r['fires']} silent={r['silent']} max dose err={r['max_err']:.1e} G-rule mismatches={r['Gmis']} max|F_sim-F_ana|={r['Ferr']:.1e} minE={r['minE']:.2f} violations={len(r['viol'])} sim-fires-but-closed-form-silent={r.get('Fa_none',0)}")
            for v in r['viol'][:3]: print("      ", v)
        L4 = [l for l in V['layers'] if l['layer'] >= 2]
        jobs = []
        for l in L4:
            if 'single_at' in l:
                jobs.append((name, parse(pts[l['both_at']]), f"layer {l['layer']} worst both-input device #{l['both_at']}", l['Sin']))
                jobs.append((name, parse(pts[l['single_at']]), f"layer {l['layer']} worst single-input device #{l['single_at']}", l['Sin']))
        ra = pool.map(check_and, jobs, chunksize=1)
        print("  event-exact AND cells (inputs at skew = that layer's input spread):")
        for r in ra: print("   ", r)
