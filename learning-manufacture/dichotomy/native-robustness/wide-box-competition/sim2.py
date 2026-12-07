"""Event-exact validation (../wide-box/pcell.py) of the competition designs.
  task1               : design A AND-creep non-commutation (physical), and its removal with C_AND <= g0_AND.
  race R|F <eps>      : worst sampled devices + constructed worst devices: every reachable (state, lesson) as a single
                        lesson, and full race histories on one persistent cell (both orders, then readout).
  comp <eps>          : composition race: F/A/B cells persistent across histories (a,b,b,a,rA,rB and b,a,a,b,rA,rB),
                        at worst sampled and constructed devices, plus the guarded-learner cases over the F-latency range.
  temp <eps> <b0> <gAfac> : knock race episodes in both orders + the readout probe, worst sampled + constructed devices."""
import sys, json, math, itertools, numpy as np
from multiprocessing import Pool
from pcell import perturb, Cell, SCAL, nominal
from ana import Gstar, dose, aux_times, fire_time
from validate2 import cellP, own_table
SP = 40.0
def parse(d):
    e = {}
    for k, v in d.items():
        if k in SCAL: e[(k, None)] = v
        else: e[(k[:-1], int(k[-1]))] = v
    return e
def dz_units(P, c, z0): return [(c.z[i] - z0[i])/dose(P, i) for i in range(3)]
def ser(e): return {f"{k[0]}{'' if k[1] is None else k[1]}": v for k, v in e.items()}
# ---------- constructed corner devices ----------
def gstar_corner(sign):
    """(a, kappa, q_fire, r) signs giving min (sign=-1) or max (+1) G* (brute force)."""
    from law import h
    best = None
    for sa, sk, sq, sr in itertools.product([-1, 1], repeat=4):
        v = (1+sq*0.05 - 0.1*(1+sr*0.05))/h(1, math.log(4)*(1+sa*0.05), 0.5*(1+sk*0.05))
        if best is None or sign*v > sign*best[0]: best = (v, (sa, sk, sq, sr))
    return best[1]
def corner_device(e, P0, kind, ports):
    """kind 'sil': gains/caps +e, G* min; 'fire': gains/caps -e, dose min, G* max.  Aux corner: earliest ERROR onset on
    the given ports (brute force over the 8 aux constants of port ports[0], applied to all ports)."""
    sa, sk, sq, sr = gstar_corner(-1 if kind == 'sil' else 1); s = 1 if kind == 'sil' else -1
    ep = {('a', None): sa*e, ('kappa', None): sk*e, ('q_fire', None): sq*e, ('r', None): sr*e}
    for i in range(3):
        ep[('g0', i)] = s*e; ep[('C', i)] = s*e
        if kind == 'fire': ep[('m_error', i)] = -e; ep[('m_ready', i)] = e
    if kind == 'fire': ep[('kz', None)] = -e
    names = ['M', 'Lm', 'Ls', 'Le', 'm_mark', 'm_silent'] + ([] if kind == 'fire' else ['m_error', 'm_ready'])
    best = None
    for sg in itertools.product([-1, 1], repeat=len(names)):
        ep2 = dict(ep)
        for n_, si in zip(names, sg):
            for i in ports: ep2[(n_, i)] = si*e
        P = perturb(P0, ep2); es = aux_times(P, ports[0])[2]
        if best is None or es < best[0]: best = (es, ep2)
    return best[1]
# ---------- race cell ----------
def race_run(args):
    name, e, tag = args
    from race_cert import RACES, AUX
    R = RACES[name]; P = perturb(cellP(R['g0'], R['C'], AUX), e)
    table, step, G_, lvl = own_table(P, R['fam'])
    st = dict(tag=tag, single=0, viol=[], Gmis=0, maxerr=0.0, hist=[])
    for (k, S), G in table.items():                      # every reachable (state, lesson) as one lesson from rest
        z = [math.log(lvl(i, k[i])) for i in range(3)]
        for b in (0.07, P['b0'], P['bmax']):
            c = Cell(P, list(z), b=b)
            for i in S: c.deliver(i, 1.0)
            c.quiesce(); st['single'] += 1
            fired = len(c.fires) == 1
            if fired != (G >= G_): st['Gmis'] += 1
            want = [0.0]*3
            if not fired:
                for i in S: want[i] = max(0.0, min(dose(P, i), math.log(P['C'][i]) - z[i]))
            err = max(max(abs((c.z[i] - z[i]) - want[i]) for i in range(3)), abs(c.b - b)) if len(c.fires) <= 1 else 99
            st['maxerr'] = max(st['maxerr'], err)
            if err > 1e-6: st['viol'].append((k, S, b, len(c.fires)))
    x, y = (0, 2), (1, 2)
    hists = [[x, y, y, x, x, y], [y, x, x, y, y, x]]
    if R['readout']: hists = [h_[:4] + [(0,), (0,), (0,)] for h_ in hists] + [[(0,), x, y, (1,), (0,), y]]
    for hist in hists:                                    # persistent cell, lessons every SP time units
        z0 = [math.log(P['g0'][i]) for i in range(3)]; c = Cell(P, list(z0)); k = (0, 0, 0); ok = True; fires_seen = []
        for n, S in enumerate(hist):
            nf0 = len(c.fires)
            for i in S: c.deliver(i, 1.0 + SP*n)
            c.quiesce(); f = len(c.fires) - nf0
            want_f = int(table[(k, S)] >= G_); k = step[(k, S)]
            zexp = [math.log(lvl(i, k[i])) for i in range(3)]
            if f != want_f or max(abs(c.z[i] - zexp[i]) for i in range(3)) > 1e-6 or abs(c.b - P['b0']) > 1e-9: ok = False
            fires_seen.append(f)
        st['hist'].append(dict(hist=[''.join(map(str, S)) for S in hist], fires=fires_seen, final_k=k, ok=ok, b_drift=c.b - P['b0'], minE=c.minE))
    return st
# ---------- composition ----------
def comp_cells(e_F, e_A, e_B, D):
    PF = perturb(cellP([D['g0F']]*3, [D['CF']]*3, D['auxF']), e_F)
    PA = perturb(cellP([D['g0'], D['w'], D['w']], [D['C0'], D['C1'], D['C1']], D['aux0']), e_A)
    PB = perturb(cellP([D['g0'], D['w'], D['w']], [D['C0'], D['C1'], D['C1']], D['aux0']), e_B)
    return PF, PA, PB
def comp_hist(args):
    e_F, e_A, e_B, D, tag = args
    PF, PA, PB = comp_cells(e_F, e_A, e_B, D)
    res = []
    for hist in (['a', 'b', 'b', 'a', 'rA', 'rB'], ['b', 'a', 'a', 'b', 'rA', 'rB'], ['rA', 'b', 'a', 'rB', 'a', 'b']):
        cells = {n: Cell(P, [math.log(P['g0'][i]) for i in range(3)]) for n, P in (('F', PF), ('A', PA), ('B', PB))}
        z0 = {n: c.z.copy() for n, c in cells.items()}; log = []; ok = True
        st = dict(F=0, A=0, B=0)
        for n, L in enumerate(hist):
            T = 1.0 + SP*n; nf = {k: len(c.fires) for k, c in cells.items()}
            t1 = None
            if L in ('a', 'b'):
                cF = cells['F']; cF.deliver(0, T); cF.quiesce()
                if len(cF.fires) > nf['F']: t1 = cF.fires[-1]
            tgt = {'a': ['A'], 'b': ['B'], 'rA': ['A'], 'rB': ['B']}[L]
            for nm in ('A', 'B'):
                c = cells[nm]; ev = []
                if nm in tgt: ev.append((T + D['t0'] if L in ('a', 'b') else T, 0))
                if t1 is not None: ev.append((t1, 1))
                for t, port in sorted(ev): c.deliver(port, t)
                c.quiesce()
            # expected discrete step
            exp_fire = {}
            if L in ('a', 'b'):
                exp_fire['F'] = st['F'] == 1; Fw = st['F']; st['F'] = 1
                for nm in ('A', 'B'):
                    if nm in tgt: exp_fire[nm] = (st[nm] == 1) or (Fw == 1)
                    else: exp_fire[nm] = False
                    if nm in tgt and not exp_fire[nm]: st[nm] = 1
            else:
                nm = tgt[0]; exp_fire[nm] = st[nm] == 1; st[nm] = 1
            got = {k: len(c.fires) - nf[k] for k, c in cells.items()}
            for k, v in exp_fire.items():
                if got[k] != int(v): ok = False
            log.append(f"{L}:" + ''.join(f"{k}{'F' if got[k] else '.'}" for k in ('F', 'A', 'B')))
        # final state check: dose counts and b
        for nm, c in cells.items():
            P = c.Pp; du = (c.z[0] - z0[nm][0])/dose(P, 0); capd = (math.log(P['C'][0]) - z0[nm][0])/dose(P, 0)
            want = min(1.0, capd) if st[nm] else 0.0
            if abs(du - want) > 1e-6 or abs(c.z[1] - z0[nm][1]) > 1e-9 or abs(c.b - P['b0']) > 1e-9: ok = False
        res.append(dict(hist=hist, log=log, final=dict(st), ok=ok, minE=min(c.minE for c in cells.values())))
    return dict(tag=tag, res=res)
def comp_case(args):
    """guarded learner (A device) with port-1 arrival t1: undosed (U) and dosed (D) port 0 at t0."""
    e_A, D, t1s, tag = args
    _, PA, _ = comp_cells({}, e_A, {}, D); z = [math.log(PA['g0'][i]) for i in range(3)]
    zd = list(z); zd[0] = math.log(min(PA['g0'][0]*math.exp(dose(PA, 0)), PA['C'][0]))
    out = dict(tag=tag, runs=0, viol=[])
    for t1 in t1s:
        for case, zz in (('U', z), ('D', zd)):
            for b in (0.07, PA['b0'], PA['bmax']):
                c = Cell(PA, list(zz), b=b)
                for t, p in sorted([(1.0 + D['t0'], 0), (1.0 + t1, 1)]): c.deliver(p, t)
                c.quiesce(); out['runs'] += 1
                if len(c.fires) != 1 or np.abs(c.z - np.array(zz)).max() > 1e-9 or abs(c.b - b) > 1e-9:
                    out['viol'].append((case, round(t1, 4), b, len(c.fires), list(np.round(c.z - np.array(zz), 6)), round(c.b - b, 6)))
        c = Cell(PA, list(z)); c.deliver(1, 1.0 + t1); c.quiesce()        # port 1 alone: silent, nothing moves
        if len(c.fires) != 0 or np.abs(c.z - np.array(z)).max() > 1e-9: out['viol'].append(('port1 alone', t1, len(c.fires)))
    return out
# ---------- temporal ----------
def temp_run(args):
    e, D, tag = args
    from validate2 import cellP as cp
    eps = D['eps']
    P = perturb(cp([D['gA'], D['wB'], D['wB']], [D['gA']*(1-eps)/(1+eps), D['wB']*(1-eps)/(1+eps), D['wB']*(1-eps)/(1+eps)], [D['auxA'], D['auxB'], D['auxB']]), e)
    P['b0'] = D['b0']*(1 + e.get(('b0', None), 0.0))
    z0 = [math.log(P['g0'][i]) for i in range(3)]; r = dict(tag=tag)
    kn = sum(P['kb']*(P['m_mark'][i] - P['m_silent'][i]) for i in (1, 2))
    for order in ('ab', 'ba'):
        c = Cell(P, list(z0))
        if order == 'ab': c.deliver(0, 1.0); c.deliver(1, 1.0 + D['Delta']); c.deliver(2, 1.0 + D['Delta'])
        else: c.deliver(1, 1.0); c.deliver(2, 1.0); c.deliver(0, 1.0 + D['Delta'])
        c.quiesce(tmax=1e5)
        db = c.b - P['b0']; want = kn if order == 'ab' else 0.0
        r[order] = dict(fires=len(c.fires), db_over_knock=db/kn, ok=(len(c.fires) == 1 and abs(db - want) < 1e-9 and np.abs(c.z - np.array(z0)).max() < 1e-12))
        # readout probe on the resulting state, spaced after quiescence
        b_state = c.b; c2 = Cell(P, list(z0), b=b_state)
        c2.deliver(0, 1.0); c2.deliver(0, 1.0 + D['tp']); c2.quiesce(tmax=1e5)
        want_f = 2 if order == 'ab' else 1
        r[order]['probe_fires'] = len(c2.fires); r[order]['probe_ok'] = (len(c2.fires) == want_f and np.abs(c2.z - np.array(z0)).max() < 1e-12)
        r[order]['probe_db'] = (c2.b - b_state)/P['kb']/(P['m_mark'][0] - P['m_silent'][0])
        r[order]['minE'] = min(c.minE, c2.minE)
    return r
def temp_corner(e, D, which):
    """constructed devices for the two readout slacks: 'kn' = latest reopen of a knocked cell, 'unk' = earliest reopen
    of an unknocked cell (signs chosen by monotonicity of T and of the knock)."""
    if which == 'kn':
        ep = {('b0', None): -e, ('kb', None): -e, ('q_fire', None): e, ('q_fast', None): -e, ('q_reopen', None): -e, ('a', None): -e,
              ('g0', 0): -e, ('C', 0): -e, ('kappa', None): e, ('r', None): -e}
        for i in (1, 2): ep[('m_mark', i)] = -e; ep[('m_silent', i)] = e
    else:
        ep = {('b0', None): e, ('q_fire', None): -e, ('q_fast', None): e, ('q_reopen', None): e, ('a', None): e, ('g0', 0): e, ('C', 0): -e,
              ('kappa', None): -e, ('r', None): e, ('Lm', 0): -e, ('M', 0): -e, ('m_mark', 0): e, ('m_silent', 0): -e}
    return ep
if __name__ == "__main__":
    mode = sys.argv[1]
    with Pool(4) as pool:
        if mode == 'task1':
            from design import DESIGNS, learning_cell
            e = 0.0775; Dd = DESIGNS['A']
            PL = learning_cell('A'); w = Dd['w']
            for label, Cand in (('C_AND = w (design A): creep possible', w), ('C_AND = w(1-e)/(1+e): creep impossible', w*(1-e)/(1+e))):
                Pand = nominal()
                for i in range(2): Pand['g0'][i] = w; Pand['C'][i] = Cand
                epA = {('g0', 0): -e, ('g0', 1): -e, ('C', 0): e, ('C', 1): e}       # AND device with C_j(theta) > g0_j(theta) when allowed
                PA_ = perturb(Pand, epA)
                def lfire(dosed):
                    zL = math.log(PL['g0'][0]) + (dose(PL, 0) if dosed else 0.0); zL = min(zL, math.log(PL['C'][0]))
                    c = Cell(PL, [zL, math.log(PL['g0'][1]), math.log(PL['g0'][2])]); c.deliver(0, 1.0); c.quiesce()
                    return (c.fires[0] - 1.0) if c.fires else None
                tL1 = lfire(True)          # L1 dosed fires; L2: undosed silent, dosed fires
                tL2 = lfire(True)
                def run(order):
                    zand = [math.log(PA_['g0'][i]) for i in range(3)]; c = Cell(PA_, list(zand)); L2d = False; T = 1.0
                    for les in order:
                        ev = []
                        if les == 'y':    # lesson y = {L1, L2}: L1 fires; L2 fires iff dosed (else it is written)
                            ev.append((T + tL1, 0))
                            if L2d: ev.append((T + tL2, 1))
                            else: L2d = True
                        else:             # lesson x = {L2}
                            if L2d: ev.append((T + tL2, 1))
                            else: L2d = True
                        for t, p in sorted(ev): c.deliver(p, t)
                        c.quiesce(); T += SP
                    return np.round(c.z[:2] - np.array(zand[:2]), 6), len(c.fires)
                print(f"task1 event-exact ({label}), state L1 dosed / L2 undosed: order y,x -> AND dz {run('yx')[0]}, fires {run('yx')[1]};  order x,y -> AND dz {run('xy')[0]}, fires {run('xy')[1]}")
        elif mode in ('R', 'F'):
            eps = sys.argv[2]; V = json.load(open(f"val_{mode}_{eps}.json")); pts = V['pts']; e = float(eps)
            sel = [(parse(pts[0]), 'nominal')]
            for kk in ['F_minus_markend', 'errstart_minus_F', 'reopen_minus_errend', 'F_minus_arrival', 'auxend_minus_pulseend', 'errstart_minus_pulseend']:
                sel.append((parse(pts[V[kk]['argmin']]), f"worst {kk} #{V[kk]['argmin']}"))
            sel.append((parse(pts[V['M2']['argmin']]), f"worst M2 #{V['M2']['argmin']}"))
            rng = np.random.default_rng(5); sel += [(parse(pts[int(j)]), f'random #{int(j)}') for j in rng.choice(len(pts), 4, replace=False)]
            from race_cert import RACES, AUX
            P0 = cellP(RACES[mode]['g0'], RACES[mode]['C'], AUX)
            sel += [(corner_device(e, P0, 'sil', [0, 1, 2]), 'constructed: min silent margin + earliest ERROR'),
                    (corner_device(e, P0, 'fire', [0, 1, 2]), 'constructed: min fire margin + earliest ERROR')]
            rs = pool.map(race_run, [(mode, p, t) for p, t in sel], chunksize=1)
            print(f"race design {mode} box +-{e*100:.3f}%: event-exact")
            for r in rs:
                print(f"  {r['tag']:50s} single-lesson runs {r['single']} (G-rule mismatches {r['Gmis']}, max dose err {r['maxerr']:.1e}, violations {len(r['viol'])})")
                for h_ in r['hist']: print(f"      history {' '.join(h_['hist'])}: fires {h_['fires']} final counts {h_['final_k']} ok={h_['ok']} b drift {h_['b_drift']:.1e} minE {h_['minE']:.1f}")
        elif mode == 'comp':
            eps = sys.argv[2]; e = float(eps); V = json.load(open(f"val_comp_{eps}.json")); pF = V['ptsF']; pA = V['ptsA']
            from comp_final import D_at
            D = D_at(e)
            Fl, Fe = parse(pF[V['F_worst_late']]), parse(pF[V['F_worst_early']])
            Akeys = [k for k in V if k.startswith(('U.', 'D.', 'A0.', 'A1.')) or k in ('A0_sil', 'A1_sil', 'A0_dosed_fire', 'coinc')]
            Asel = sorted({V[k]['argmin'] for k in Akeys})
            # constructed: F at min fire margin (latest), A at min silent margin (constructed), B at min fire margin
            P0F = cellP([D['g0F']]*3, [D['CF']]*3, D['auxF']); P0A = cellP([D['g0'], D['w'], D['w']], [D['C0'], D['C1'], D['C1']], D['aux0'])
            cF = corner_device(e, P0F, 'fire', [0]); cAs = corner_device(e, P0A, 'sil', [0, 1]); cAf = corner_device(e, P0A, 'fire', [0, 1])
            jobs = [(Fl, parse(pA[j]), parse(pA[(j+1) % len(pA)]), D, f"F late #{V['F_worst_late']}, A worst #{j}") for j in Asel]
            jobs += [(Fe, parse(pA[j]), parse(pA[j]), D, f"F early #{V['F_worst_early']}, A=B worst #{j}") for j in Asel[:6]]
            jobs += [(cF, cAs, cAf, D, "constructed: F min fire margin, A min silent margin, B min fire margin"),
                     (cF, cAf, cAs, D, "constructed: F min fire margin, A min fire margin, B min silent margin")]
            rs = pool.map(comp_hist, jobs, chunksize=1)
            print(f"composition race box +-{e*100:.4f}%: event-exact histories (F, A, B persistent cells, lessons every {SP})")
            for r in rs:
                print(f"  {r['tag']}")
                for h_ in r['res']: print(f"      {' '.join(h_['log'])}  final {h_['final']} ok={h_['ok']} minE {h_['minE']:.1f}")
            t1s = list(np.linspace(V['t1'][0], V['t1'][1], 9))
            cs = pool.map(comp_case, [(parse(pA[j]), D, t1s, f"A #{j}") for j in Asel] + [(cAs, D, t1s, 'constructed A min silent'), (cAf, D, t1s, 'constructed A min fire')], chunksize=1)
            print("  guarded-learner cases over the F latency range (9 t1 values x U/D x 3 b values + port 1 alone):")
            for c in cs: print(f"      {c['tag']:28s} runs {c['runs']} violations {len(c['viol'])} {c['viol'][:2]}")
        elif mode == 'temp':
            eps = sys.argv[2]; e = float(eps); V = json.load(open(f"val_temp_{eps}.json")); pts = V['pts']; D = V['D']
            for k in ('auxA', 'auxB'): D[k] = dict(D[k])
            sel = [(parse(pts[0]), 'nominal')] + [(parse(pts[V[k]['argmin']]), f"worst {k} #{V[k]['argmin']}") for k in V if '.' in k or k == 'b_below_cap']
            rng = np.random.default_rng(7); sel += [(parse(pts[int(j)]), f'random #{int(j)}') for j in rng.choice(len(pts), 4, replace=False)]
            sel += [(temp_corner(e, D, 'kn'), 'constructed: latest knocked reopen'), (temp_corner(e, D, 'unk'), 'constructed: earliest unknocked reopen')]
            rs = pool.map(temp_run, [(p, D, t) for p, t in sel], chunksize=1)
            print(f"temporal race box +-{e*100:.3f}% b0={D['b0']} Delta={D['Delta']:.4f} tp={D['tp']:.3f}: event-exact (race episode both orders, then probe)")
            for r in rs:
                print(f"  {r['tag']:46s} a->b: fires {r['ab']['fires']} db/knock {r['ab']['db_over_knock']:.6f} ok={r['ab']['ok']} probe fires {r['ab']['probe_fires']} ok={r['ab']['probe_ok']} | "
                      f"b->a: fires {r['ba']['fires']} db/knock {r['ba']['db_over_knock']:.1e} ok={r['ba']['ok']} probe fires {r['ba']['probe_fires']} (probe knock {r['ba']['probe_db']:.4f}) ok={r['ba']['probe_ok']}")
