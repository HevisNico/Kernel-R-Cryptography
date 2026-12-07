"""Sampled validation (nominal + 600 uniform + 200 vertices of all 41 constants, per cell independently) of the
competition designs, closed-form engine (../wide-box/ana.py).
  race R|F <eps> : in-cell race cell; own reachable table over the family, per-device margin, table == certified table,
                   race + readout per device, M1 slacks over reachable (state, lesson) x b in {0.07, b0, b_max}.
  comp <eps>     : composition race; 801 F devices (singleton learner) and 801 guarded-learner devices (A/B), every A
                   device checked against the pooled F latency range (t1 grid), margins and M1 slacks.
  temp <eps> <b0> <gAfac> : temporal (knock) race: per device, race episode both orders and the b readout window."""
import sys, math, json, itertools, numpy as np
from multiprocessing import Pool
from pcell import keys, perturb, nominal, hfun
from ana import aux_times, fire_time, Gstar, dose, Hvec
from t1_ana import sample
MU = 1/8000; KEYS = keys()
def pts_for(eps, seed0):
    return [{}] + sample(eps, 600, seed0) + sample(eps, 200, seed0 + 1, vertex=True)
def cellP(g0, C, aux):
    P = nominal()
    for i in range(3):
        P['g0'][i] = g0[i]; P['C'][i] = C[i]
        for k in ('M', 'Lm', 'Ls', 'Le'): P[k][i] = aux[i][k] if isinstance(aux, list) else aux[k]
    return P
# ---------------- race cell ----------------
def own_table(P, family, kmax=8):
    G_ = Gstar(P); lvl = lambda i, k: min(P['g0'][i]*math.exp(k*dose(P, i)), P['C'][i])
    k0 = (0, 0, 0); seen = {k0}; st = [k0]; table = {}; step = {}
    while st:
        k = st.pop()
        for S in family:
            G = sum(lvl(i, k[i]) for i in S); table[(k, S)] = G
            if G >= G_: step[(k, S)] = k; continue
            k2 = tuple(k[i]+1 if (i in S and lvl(i, k[i]) < P['C'][i]) else k[i] for i in range(3)); step[(k, S)] = k2
            if k2 not in seen and max(k2) <= kmax: seen.add(k2); st.append(k2)
    return table, step, G_, lvl
def race_point(args):
    name, e = args
    from race_cert import RACES, AUX
    R = RACES[name]; P = perturb(cellP(R['g0'], R['C'], AUX), e)
    table, step, G_, lvl = own_table(P, R['fam'])
    out = {str(kS): int(G >= G_) for kS, G in table.items()}
    m2 = min(abs(G/G_ - 1) for G in table.values())
    x, y = (0, 2), (1, 2); z = (0, 0, 0)
    kx, ky = step[(z, x)], step[(z, y)]
    race = (table[(z, x)] < G_ and table[(z, y)] < G_ and all(table[(kk, w)] >= G_ for kk in (kx, ky) for w in (x, y)) and kx != ky)
    rd = None
    if R['readout']:
        def cnt(k):
            c = 0
            while table[(k, (0,))] < G_ and c < 8: k = step[(k, (0,))]; c += 1
            return c
        rd = (cnt(kx), cnt(ky)); race = race and rd[0] != rd[1]
    w = dict(F_minus_markend=1e9, errstart_minus_F=1e9, reopen_minus_errend=1e9, F_minus_arrival=1e9, auxend_minus_pulseend=1e9, errstart_minus_pulseend=1e9)
    AT = [aux_times(P, i) for i in range(3)]; lats = []
    for (k, S), G in table.items():
        for i in S:
            w['errstart_minus_pulseend'] = min(w['errstart_minus_pulseend'], AT[i][2] - 1.0); w['auxend_minus_pulseend'] = min(w['auxend_minus_pulseend'], AT[i][3] - 1.0)
        F, _ = fire_time(P, [lvl(i, k[i]) for i in S], [0.0]*len(S))
        if F is None: continue
        lats.append(F)
        for i in S:
            u0, me, es, ee = AT[i]
            for b in (0.07, P['b0'], P['bmax']):
                Rr = F + math.log(P['q_fire']/P['q_fast'])/P['a'] + math.log(P['q_fast']/P['q_reopen'])/b
                w['F_minus_markend'] = min(w['F_minus_markend'], F - me); w['errstart_minus_F'] = min(w['errstart_minus_F'], es - F)
                w['reopen_minus_errend'] = min(w['reopen_minus_errend'], Rr - ee); w['F_minus_arrival'] = min(w['F_minus_arrival'], F)
    return dict(out=out, m2=m2, race=bool(race), readout=rd, worst=w, lat=(min(lats), max(lats)))
# ---------------- composition ----------------
def comp_designs(eps):
    from comp_final import D_at
    return D_at(eps)
def compF_point(args):
    e, D = args; P = perturb(cellP([D['g0F']]*3, [D['CF']]*3, D['auxF']), e); G_ = Gstar(P)
    g_d = min(P['g0'][0]*math.exp(dose(P, 0)), P['C'][0])
    F, _ = fire_time(P, [g_d], [0.0]); u0, me, es, ee = aux_times(P, 0)
    Rr = min(F + math.log(P['q_fire']/P['q_fast'])/P['a'] + math.log(P['q_fast']/P['q_reopen'])/b for b in (0.07, P['b0'], P['bmax']))
    return dict(sil=G_/P['g0'][0] - 1, fire=g_d/G_ - 1, F=F, slack=dict(F_minus_markend=F - me, errstart_minus_F=es - F, reopen_minus_errend=Rr - ee,
                auxend_minus_pulseend=ee - 1, errstart_minus_pulseend=es - 1))
def compA_point(args):
    e, D, t1s = args
    P = perturb(cellP([D['g0'], D['w'], D['w']], [D['C0'], D['C1'], D['C1']], D['aux0']), e); G_ = Gstar(P); thr = P['q_fire'] - P['r']
    t0 = D['t0']; g0 = P['g0'][0]; w = P['g0'][1]                    # port 1: z0 = ln w >= ln C1 on every device -> fixed
    g_d = min(g0*math.exp(dose(P, 0)), P['C'][0])
    AT0 = aux_times(P, 0); AT1 = aux_times(P, 1)
    r = dict(A0_sil=G_/g0 - 1, A1_sil=G_/w - 1, A0_dosed_fire=g_d/G_ - 1, coinc=1e9, w1_fixed=float(P['g0'][1] >= P['C'][1]))
    sl = dict(); upd = lambda k, v: sl.__setitem__(k, min(sl.get(k, 1e9), v))
    # readout fire run and undosed silent run of port 0 alone
    F, _ = fire_time(P, [g_d], [0.0])
    for b in (0.07, P['b0'], P['bmax']):
        Rr = F + math.log(P['q_fire']/P['q_fast'])/P['a'] + math.log(P['q_fast']/P['q_reopen'])/b
        upd('A0.F_minus_markend', F - AT0[1]); upd('A0.errstart_minus_F', AT0[2] - F); upd('A0.reopen_minus_errend', Rr - AT0[3])
    upd('A0.errstart_minus_pulseend', AT0[2] - 1); upd('A0.auxend_minus_pulseend', AT0[3] - 1); upd('A1.auxend_minus_pulseend', AT1[3] - 1)
    tt = np.linspace(0, 4, 8001)
    for t1 in t1s:
        for case, g in (('U', g0), ('D', g_d)):
            offs = [t0, t1]; F, _ = fire_time(P, [g, w], offs, tgrid=tt)
            if F is None: upd(case + '.FIRE', -1.0); continue
            if case == 'U':
                pk = (g*Hvec(tt - t0, P['a'], P['kappa']) + w*Hvec(tt - t1, P['a'], P['kappa'])).max()
                r['coinc'] = min(r['coinc'], pk/thr - 1)
            for b in (0.07, P['b0'], P['bmax']):
                Rr = F + math.log(P['q_fire']/P['q_fast'])/P['a'] + math.log(P['q_fast']/P['q_reopen'])/b
                upd(case + '.reopen_minus_errend0', Rr - (t0 + AT0[3])); upd(case + '.reopen_minus_errend1', Rr - (t1 + AT1[3]))
            upd(case + '.F_minus_last_arrival', F - max(t0, t1)); upd(case + '.F_minus_markend0', F - (t0 + AT0[1]))
            upd(case + '.F_minus_markend1', F - (t1 + AT1[1])); upd(case + '.errstart0_minus_F', t0 + AT0[2] - F)
    r['slack'] = sl; return r
# ---------------- temporal ----------------
def temp_point(args):
    e, D = args
    from temporal import fire_lat
    P = perturb(cellP([D['gA'], D['wB'], D['wB']], [D['gA']*(1-D['eps'])/(1+D['eps']), D['wB']*(1-D['eps'])/(1+D['eps'])*1.0, D['wB']*(1-D['eps'])/(1+D['eps'])],
                      [D['auxA'], D['auxB'], D['auxB']]), e)
    P['b0'] = D['b0']*(1 + e.get(('b0', None), 0.0))
    G_ = Gstar(P); thr = P['q_fire'] - P['r']; a, k = P['a'], P['kappa']
    AT = [aux_times(P, i) for i in range(3)]
    r = dict(A_fire=P['g0'][0]/G_ - 1, B_sil=G_/(P['g0'][1] + P['g0'][2]) - 1, capped=float(all(P['g0'][i] >= P['C'][i] for i in range(3))))
    T = lambda b: math.log(P['q_fire']/P['q_fast'])/a + math.log(P['q_fast']/P['q_reopen'])/b
    FA = fire_time(P, [P['g0'][0]], [0.0])[0]
    Delta = D['Delta']; tp = D['tp']
    res = (P['g0'][1] + P['g0'][2])*Hvec(np.array([Delta]), a, k)[0]
    FAb = fire_lat(P['g0'][0], a, k, thr, res)
    dq = P['q_reopen'] - P['r']; FAp = fire_lat(P['g0'][0], a, k, thr, dq)
    kn = sum(P['kb']*(P['m_mark'][i] - P['m_silent'][i]) for i in (1, 2))*D.get('nburst', 1)
    b_kn = P['b0'] + kn
    sl = {}
    sl['A.F_minus_markend'] = min(FA, FAb, FAp) - AT[0][1]
    sl['A.auxend_minus_pulseend'] = AT[0][3] - 1; sl['B.auxend_minus_pulseend'] = min(AT[1][3], AT[2][3]) - 1
    sl['ba.alpha_after_beta_aux'] = Delta - max(1.0, AT[1][3], AT[2][3])
    sl['ab.beta_after_FIRE'] = Delta + min(AT[1][0], AT[2][0]) - FA
    sl['ab.beta_inside_refractory'] = FA + T(P['b0']) - (Delta + max(1.0, AT[1][1], AT[2][1]))
    sl['b_below_cap'] = P['bmax'] - (b_kn + P['kb']*(P['m_mark'][0] - P['m_silent'][0]))
    sl['probe.kn_reopened_before_tp'] = tp - (FA + T(b_kn))
    sl['probe.unk_inside_refractory'] = FA + T(P['b0']) - (tp + max(1.0, AT[0][1]))
    sl['probe.A_aux_ready'] = tp - AT[0][3]
    r['slack'] = sl; r['FA'] = FA; r['T_unk'] = T(P['b0']); r['T_kn'] = T(b_kn); return r
def summarize(name, rs, keys_):
    lines = []
    for kk in keys_:
        vals = [r['slack'][kk] if 'slack' in r else r['worst'][kk] for r in rs]; j = int(np.argmin(vals))
        lines.append((kk, min(vals), j, int(sum(v <= 0 for v in vals))))
    return lines
if __name__ == "__main__":
    mode = sys.argv[1]; eps = float(sys.argv[2]); out = dict(mode=mode, eps=eps)
    with Pool(4) as pool:
        if mode in ('R', 'F'):
            from race_cert import certify
            cert, s = certify(mode, eps); cert_out = {str(kS): v for kS, v in s.out.items()}
            pts = pts_for(eps, 11); rs = pool.map(race_point, [(mode, p) for p in pts], chunksize=8)
            flips = sum(r['out'] != cert_out for r in rs); m2 = [r['m2'] for r in rs]; nr = sum(not r['race'] for r in rs)
            print(f"race design {mode}, box +-{eps*100:.3f}% ({len(pts)} devices): certified exact: ok={cert['ok']}")
            print(f"  M2 per-device margin min {min(m2):.3e} (need >= {MU:.3e}) at #{int(np.argmin(m2))}; devices below: {sum(m < MU for m in m2)}; "
                  f"devices whose own table differs from the certified table: {flips}; devices without the race{'+readout' if mode == 'R' else ''}: {nr}")
            for kk, v, j, nneg in summarize(mode, rs, ['F_minus_markend', 'errstart_minus_F', 'reopen_minus_errend', 'F_minus_arrival', 'auxend_minus_pulseend', 'errstart_minus_pulseend']):
                print(f"  M1 {kk:24s} min {v:+.5f} at #{j} (#<=0: {nneg})"); out[kk] = dict(min=v, argmin=j, nneg=nneg)
            print(f"  latency range [{min(r['lat'][0] for r in rs):.4f}, {max(r['lat'][1] for r in rs):.4f}]")
            out['M2'] = dict(min=min(m2), argmin=int(np.argmin(m2)), flips=flips, norace=nr)
        elif mode == 'comp':
            D = comp_designs(eps); ptsF = pts_for(eps, 21); ptsA = pts_for(eps, 23)
            rF = pool.map(compF_point, [(p, D) for p in ptsF], chunksize=8)
            Fl = [r['F'] for r in rF]; t1s = np.linspace(min(Fl), max(Fl), 25)
            print(f"composition race, box +-{eps*100:.4f}% (801 F devices, 801 guarded-learner devices)")
            print(f"  F: silent margin min {min(r['sil'] for r in rF):.3e}, fire margin min {min(r['fire'] for r in rF):.3e}; latency range [{min(Fl):.4f}, {max(Fl):.4f}] "
                  f"(certified [{D['F_lat'][0]:.4f}, {D['F_lat'][1]:.4f}])")
            for kk in rF[0]['slack']:
                v = [r['slack'][kk] for r in rF]; print(f"  F.{kk:28s} min {min(v):+.5f} at #{int(np.argmin(v))}")
            rA = pool.map(compA_point, [(p, D, t1s) for p in ptsA], chunksize=8)
            for kk in ('A0_sil', 'A1_sil', 'A0_dosed_fire', 'coinc'):
                v = [r[kk] for r in rA]; print(f"  A margin {kk:14s} min {min(v):.3e} at #{int(np.argmin(v))} (#< MU: {sum(x < MU for x in v)})"); out[kk] = dict(min=min(v), argmin=int(np.argmin(v)))
            print(f"  port 1 fixed (z0 >= ln C1) on all devices: {all(r['w1_fixed'] for r in rA)}")
            for kk in rA[0]['slack']:
                v = [r['slack'][kk] for r in rA]; j = int(np.argmin(v)); print(f"  {kk:28s} min {min(v):+.5f} at #{j} (#<=0: {sum(x <= 0 for x in v)})"); out[kk] = dict(min=min(v), argmin=j)
            out['F_worst_late'] = int(np.argmax(Fl)); out['F_worst_early'] = int(np.argmin(Fl)); out['t1'] = [float(min(Fl)), float(max(Fl))]
            out['ptsF'] = ptsF; out['ptsA'] = ptsA
        elif mode == 'temp':
            b0 = float(sys.argv[3]); fac = float(sys.argv[4])
            from temporal import tuned, certify as tcert
            from law import gstar_range
            D = tuned(eps, b0); D['gA'] = fac*gstar_range(eps)[1]/(1-eps); c = tcert(eps, D); D['tp'] = c['tp']; D['eps'] = eps
            pts = pts_for(eps, 31); rs = pool.map(temp_point, [(p, D) for p in pts], chunksize=8)
            print(f"temporal (knock) race, box +-{eps*100:.3f}%, b0={b0}, gA={D['gA']:.4f}, wB={D['wB']:.4f}, Delta={D['Delta']:.4f}, tp={D['tp']:.3f} ({len(pts)} devices); exact certificate ok={c['ok']}")
            for kk in ('A_fire', 'B_sil'):
                v = [r[kk] for r in rs]; print(f"  margin {kk} min {min(v):.4f}")
            print(f"  all ports fixed (z0 >= ln C): {all(r['capped'] for r in rs)}")
            for kk in rs[0]['slack']:
                v = [r['slack'][kk] for r in rs]; j = int(np.argmin(v)); print(f"  {kk:30s} min {min(v):+.5f} at #{j} (#<=0: {sum(x <= 0 for x in v)})"); out[kk] = dict(min=min(v), argmin=j)
            print(f"  T_unk range [{min(r['T_unk'] for r in rs):.3f},{max(r['T_unk'] for r in rs):.3f}]  T_kn range [{min(r['T_kn'] for r in rs):.3f},{max(r['T_kn'] for r in rs):.3f}]")
            out['D'] = {k: v for k, v in D.items()}; out['pts'] = pts
        if mode in ('R', 'F'): out['pts'] = pts
    ser = lambda p: {f"{k[0]}{'' if k[1] is None else k[1]}": v for k, v in p.items()}
    for kk in ('pts', 'ptsF', 'ptsA'):
        if kk in out: out[kk] = [ser(p) for p in out[kk]]
    json.dump(out, open(f"val_{mode}_{eps}.json", "w"), default=float)
