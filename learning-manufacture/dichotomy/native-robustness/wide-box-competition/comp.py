"""Task 2c: race by composition.  Cells: flag F (one learning port, design-A singleton learner), guarded learners
A and B (port 0: learning lesson/readout port; port 1: non-learning coincidence input fed by F's FIRE).
Lessons: a = {F0 at 0, A0 at t0}, b = {F0 at 0, B0 at t0}; readouts rA = {A0}, rB = {B0}; every lesson word admissible.
Discrete system: F written by its first lesson; afterwards F fires at t1 in [Lmin, Lmax] and pulses port 1 of A and B.
A (B) fires iff A0 dosed, or (port 0 pulsed and port 1 pulsed) [coincidence]; port 1 alone is silent; A0 alone undosed
is silent and writes one dose.  Race: a then b -> A written, B blocked forever (and vice versa).
Port 1 cap C1 = w(1-eps)/(1+eps) <= g0 on every device: port 1 never moves (no creep).
Exact box certificate: margins (per-device, 1/8000) and M1 timing slacks over gains, thr, (a,kappa) corners, aux
corners and t1 scanned over F's latency range."""
import sys, math, itertools, numpy as np
from law import gstar_range, d_range, h, MU
from chain import layer1, F2, peak2, thr_range, ak_corners, lat
from aux import aux_extremes, reopen_min_after_F, m1_slacks, energy_bound
NT1 = 41
def design(e, t0=None, aux0=None, aux1=None):
    glo, _ = gstar_range(e); g0 = glo/((1+e)*(1+1.001*MU)); C0 = g0*math.exp(d_range(e)[0])
    D = dict(g0F=g0, CF=C0, g0=g0, C0=C0, w=g0, C1=g0*(1-e)/(1+e),
             auxF=aux0 or dict(M=46.0, Lm=20.0, Ls=1.6, Le=40.0), aux0=aux0 or dict(M=46.0, Lm=20.0, Ls=1.6, Le=40.0),
             aux1=aux1 or dict(M=46.0, Lm=20.0, Ls=1.6, Le=40.0))
    sil, fir, Lmin, Lmax = layer1(e, g0, 1, C0)
    D['t0'] = t0 if t0 is not None else 0.5*(Lmin+Lmax); D['F_lat'] = (Lmin, Lmax); D['F_marg'] = (sil, fir)
    return D
def certify(e, D, verbose=False):
    tl, th = thr_range(e); glo, ghi = gstar_range(e); dmin, dmax = d_range(e)
    Lmin, Lmax = D['F_lat']; t0 = D['t0']; out = {}
    # F cell (singleton learner): margins + M1 as in design A
    out['F_sil'], out['F_fire'] = D['F_marg']
    sF = m1_slacks(e, D['auxF'], Lmin, Lmax, 0.0, 1.1)
    for k in ['F_minus_markend', 'errstart_minus_F', 'reopen_minus_errend', 'auxend_minus_pulseend', 'errstart_minus_pulseend']: out['F.' + k] = sF[k]
    # A cell
    g0, C0, w = D['g0'], D['C0'], D['w']
    out['A0_alone_sil'] = glo/(g0*(1+e)) - 1                    # undosed port 0 alone silent
    out['A1_alone_sil'] = glo/(w*(1+e)) - 1                     # port 1 alone silent (C1 < g0: no creep)
    lvl_lo = min(g0*(1-e)*math.exp(dmin), C0*(1-e)); lvl_hi = min(g0*(1+e)*math.exp(dmax), C0*(1+e))
    out['A0_dosed_fire'] = lvl_lo/ghi - 1                       # readout: dosed port 0 alone fires
    s0 = m1_slacks(e, D['aux0'], *_lat_range(e, lvl_lo, lvl_hi), 0.0, 1.1)   # readout fire runs and undosed silent runs
    for k in ['F_minus_markend', 'errstart_minus_F', 'reopen_minus_errend', 'auxend_minus_pulseend', 'errstart_minus_pulseend']: out['A0.' + k] = s0[k]
    lo0, hi0 = aux_extremes(e, D['aux0']); lo1, hi1 = aux_extremes(e, D['aux1'])
    out['A1.auxend_minus_pulseend'] = lo1[3] - 1.0
    rmin = reopen_min_after_F(e, 1.1)
    worst = {}
    def upd(k, v):
        if v < worst.get(k, 1e9): worst[k] = v
    for t1 in np.linspace(Lmin, Lmax, NT1):
        for case, (gA_lo, gA_hi) in (('U', (g0*(1-e), g0*(1+e))), ('D', (lvl_lo, lvl_hi))):
            Fe = 1e9; Fl = -1e9; pk = 1e9
            for a, k in ak_corners(e):
                d = t1 - t0
                if d >= 0: fe = t0 + F2(gA_hi, w*(1+e), d, a, k, tl); fl = F2(gA_lo, w*(1-e), d, a, k, th)
                else: fe = t1 + F2(w*(1+e), gA_hi, -d, a, k, tl); fl = F2(w*(1-e), gA_lo, -d, a, k, th)
                if fl is None: pk = -1; Fl = 1e9; break
                fl = (t0 + fl) if d >= 0 else (t1 + fl)
                Fe = min(Fe, fe); Fl = max(Fl, fl)
                if case == 'U':
                    pk = min(pk, (peak2(gA_lo, w*(1-e), d, a, k) if d >= 0 else peak2(w*(1-e), gA_lo, -d, a, k))/th - 1)
            if case == 'U': upd('coinc_margin', pk)
            upd(case + '.F_minus_last_arrival', Fe - max(t0, t1))
            upd(case + '.F_minus_markend0', Fe - (t0 + hi0[1])); upd(case + '.F_minus_markend1', Fe - (t1 + hi1[1]))
            upd(case + '.errstart0_minus_F', (t0 + lo0[2]) - Fl)
            upd(case + '.reopen_minus_errend0', Fe + rmin - (t0 + hi0[3]))
            upd(case + '.reopen_minus_errend1', Fe + rmin - (t1 + hi1[3]))
    out.update(worst)
    out['energy'] = max(energy_bound(e, C0, D['aux0']), energy_bound(e, C0, D['aux1']))
    margins = [out[k] for k in ['F_sil', 'F_fire', 'A0_alone_sil', 'A1_alone_sil', 'A0_dosed_fire', 'coinc_margin']]
    slacks = [v for k, v in out.items() if '.' in k]
    out['min_margin'] = min(margins); out['min_slack'] = min(slacks)
    out['ok'] = out['min_margin'] >= MU and out['min_slack'] > 0 and out['energy'] < 500
    return out
def _lat_range(e, Glo, Ghi):
    tl, th = thr_range(e)
    Lmin = min(lat(Ghi, a, k, tl) for a, k in ak_corners(e)); Ls = [lat(Glo, a, k, th) for a, k in ak_corners(e)]
    return Lmin, (1.0 if any(L is None for L in Ls) else max(Ls))
def best_t0(e, D, n=21):
    Lmin, Lmax = D['F_lat']; best = None
    for t0 in np.linspace(Lmin - 0.1, Lmax + 0.1, n):
        D2 = dict(D); D2['t0'] = t0; c = certify(e, D2)
        sc = min(c['min_slack'], 10*c['min_margin'])
        if best is None or sc > best[0]: best = (sc, t0, c)
    return best
if __name__ == "__main__":
    for e in [0.03, 0.06, 0.075, 0.08, 0.0805, 0.081, 0.0813]:
        D = design(e); sc, t0, c = best_t0(e, D)
        print(f"eps={e}: t0*={t0:.3f} ok={c['ok']} min margin {c['min_margin']:+.2e} min slack {c['min_slack']:+.4f} energy {c['energy']:.0f}", flush=True)
        print("    ", {k: round(v, 4) for k, v in c.items() if isinstance(v, float)})
