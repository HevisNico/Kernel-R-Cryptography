"""T1 event-exact validation: full grid x subsets x skews at selected parameter points (nominal, worst
points of the analytic sweep, random points). Checks the M1 dichotomy literally on the simulated state."""
import sys, math, json, itertools, numpy as np
from multiprocessing import Pool
from pcell import nominal, perturb, Cell, SCAL, VEC
from ana import Gstar, dose, fire_time
from t1_ana import grid_levels, SUBSETS, sample
P0 = nominal()

def parse(d):
    e = {}
    for k, v in d.items():
        if k in SCAL: e[(k, None)] = v
        else: e[(k[:-1], int(k[-1]))] = v
    return e

def pats(n, dl):
    if n == 1 or dl == 0: return [tuple([0.0]*n)]
    if n == 2: return [(0, dl), (dl, 0)]
    return sorted(set(itertools.permutations((0, 0, dl))) | set(itertools.permutations((0, dl/2, dl))))

def check_point(args):
    eps, bvals, tag = args
    P = perturb(P0, eps); lv = [grid_levels(P, i) for i in range(3)]
    G_ = Gstar(P); mdose = [P['kb']*(P['m_mark'][i]-P['m_silent'][i]) for i in range(3)]
    stats = dict(tag=tag, runs=0, fires=0, silent=0, viol=[], max_err=0.0, minE=100.0, Gmismatch=0, Ferr=0.0)
    for S in SUBSETS:
        for combo in itertools.product(*[lv[i] for i in S]):
            z = [math.log(P['g0'][i]) for i in range(3)]
            for i, c in zip(S, combo): z[i] = c[1]
            G = sum(math.exp(z[i]) for i in S)
            for dl in [0.0, 1e-3, 1e-2]:
                for offs in pats(len(S), dl):
                    for b in bvals:
                        c = Cell(P, list(z), b=b)
                        for i, o in sorted(zip(S, offs), key=lambda x: x[1]): c.deliver(i, 1.0 + o)
                        c.quiesce()
                        stats['runs'] += 1; stats['minE'] = min(stats['minE'], c.minE)
                        dz = c.z - np.array(z); db = c.b - b
                        if dl == 0 and ((len(c.fires) > 0) != (G >= G_)): stats['Gmismatch'] += 1
                        if len(c.fires) == 1:
                            stats['fires'] += 1
                            Fa, _ = fire_time(P, [math.exp(z[i]) for i in S], list(offs))
                            stats['Ferr'] = max(stats['Ferr'], abs((c.fires[0]-1.0) - Fa))
                            err = max(np.abs(dz).max(), abs(db))
                            exp = dict(kind='fire')
                        elif len(c.fires) == 0:
                            stats['silent'] += 1
                            want = np.zeros(3)
                            for i in S: want[i] = min(dose(P, i), math.log(P['C'][i]) - z[i]) if z[i] < math.log(P['C'][i]) else 0.0
                            err = max(np.abs(dz - want).max(), abs(db))
                        else:
                            err = 99
                        stats['max_err'] = max(stats['max_err'], err)
                        if err > 1e-6:
                            stats['viol'].append(dict(S=S, k=[x[0] for x in combo], offs=offs, b=b, nf=len(c.fires),
                                                      dz_doses=list(np.round(dz/[dose(P, i) for i in range(3)], 5)),
                                                      db_doses=round(db/0.1, 5)))
    return stats

if __name__ == "__main__":
    pts = [({}, 'nominal')]
    for box in ['0.003', '0.1']:
        J = json.load(open(f't1_ana_{box}.json'))
        for kk in ['F_minus_markend', 'errstart_minus_F', 'R_minus_errend', 'F_minus_arrival']:
            j = int(np.argmin([r['worst'][kk] for r in J])); pts.append((parse(J[j]['eps']), f'{box} worst {kk}'))
    for e in sample(0.003, 8, 41): pts.append((e, '0.003 rand'))
    for e in sample(0.1, 8, 42): pts.append((e, '0.1 rand'))
    jobs = [(e, [P0['b0'], 0.07] if t == 'nominal' else [perturb(P0, e)['b0']], t) for e, t in pts]
    with Pool(3) as pool: res = pool.map(check_point, jobs, chunksize=1)
    for r in res:
        print(f"{r['tag']:32s} runs={r['runs']} fires={r['fires']} silent={r['silent']} max_dose_err={r['max_err']:.2e} "
              f"G-rule mismatches={r['Gmismatch']} max|F_sim-F_ana|={r['Ferr']:.1e} minE={r['minE']:.2f} violations={len(r['viol'])}")
        for v in r['viol'][:4]: print("     ", v)
    json.dump(res, open('t1_sim.json', 'w'), default=float, indent=0)
