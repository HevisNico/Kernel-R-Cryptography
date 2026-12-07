"""Task 2b: temporal competition (blocked regime) with whole doses, outcome read through b.
One cell.  Port 0 = A (strong, fires alone), ports 1,2 = B (weak, silent).  All ports have C <= g0 on every device
(C = g0 (1-eps)/(1+eps)): z never moves, so every dose is a b knock (whole MARK under protection, (m_mark-m_silent)/2).
 Race episode: lessons alpha = {A} and beta = {B} in consecutive slots Delta apart, either order.
   alpha->beta: A fires at F_A; beta arrives at Delta inside the refractory: B knocks, b += d1 + d2 (whole), no z.
   beta->alpha: beta silent (no write: capped), finished before alpha arrives; A fires; b unchanged.
   => non-commuting pair at birth; the state differs in b (write-once trace: b never decreases).
 Readout Pi: alpha at 0, alpha again at tp.  Knocked (b >= b0(1-e) + dmin_1 + dmin_2): the cell has reopened before tp,
   the second alpha FIRES.  Unknocked (b <= b0(1+e)): the second alpha falls entirely in the refractory (no FIRE, one knock).
Exact extremes by corners/monotonicity.  T(b) = ln(q_fire/q_fast)/a + ln(q_fast/q_reopen)/b (FIRE -> reopen)."""
import sys, math, itertools, numpy as np
from scipy.optimize import brentq
from law import gstar_range, h, MU, A0, K0
from chain import thr_range, ak_corners
from aux import aux_extremes, energy_bound
QF, QFA, QRE, R0 = 1.0, 0.25, 0.1, 0.1
def T_range(e, blo, bhi):
    """min over box of T at b<=bhi and max at b>=blo (q thresholds and a perturbed)."""
    Tmin = math.log(QF*(1-e)/(QFA*(1+e)))/(A0*(1+e)) + math.log(QFA*(1-e)/(QRE*(1+e)))/bhi
    Tmax = math.log(QF*(1+e)/(QFA*(1-e)))/(A0*(1-e)) + math.log(QFA*(1+e)/(QRE*(1-e)))/blo
    return Tmin, Tmax
def knock_range(e, n=1):
    """b increment of one whole MARK under protection: kb (m_mark - m_silent)."""
    lo = 0.5*(1-e)*(1.0*(1-e) - 0.8*(1+e)); hi = 0.5*(1+e)*(1.0*(1+e) - 0.8*(1-e)); return n*lo, n*hi
def fire_lat(G, a, k, thr, dq=0.0):
    """first t with G H(t) + dq e^{-k t} >= thr (H = single canonical pulse response from 0); None if never (t<=1)."""
    f = lambda t: G*h(t, a, k) + dq*math.exp(-k*t) - thr
    if f(1.0) < 0: return None
    if f(0.0) >= 0: return 0.0
    return brentq(f, 0.0, 1.0, xtol=1e-14)
def A_latency(e, gA, dq_lo=0.0, dq_hi=0.0):
    tl, th = thr_range(e); lo = 1e9; hi = -1e9
    for a, k in ak_corners(e):
        lo = min(lo, fire_lat(gA*(1+e), a, k, tl, dq_hi))
        L = fire_lat(gA*(1-e), a, k, th, dq_lo)
        hi = max(hi, 1.0 if L is None else L)
    return lo, hi
def certify(e, D, verbose=False):
    out = {}; glo, ghi = gstar_range(e)
    gA, wB, b0 = D['gA'], D['wB'], D['b0']
    out['A_fire_margin'] = gA*(1-e)/ghi - 1                       # A alone fires (from rest)
    out['B_silent_margin'] = glo/(2*wB*(1+e)) - 1                 # beta (2 ports) silent
    out['A_plus_res_ok'] = 1.0
    loA, hiA = aux_extremes(e, D['auxA']); loB, hiB = aux_extremes(e, D['auxB'])
    # residual charge of beta when alpha arrives at Delta (beta first): q - r <= 2 wB(1+e) H(Delta) (+ 0 lower)
    from chain import H1
    res = max(2*wB*(1+e)*H1(D['Delta'], a, k) for a, k in ak_corners(e))
    FAr = A_latency(e, gA)                                         # alpha from rest
    FAb = A_latency(e, gA, 0.0, res)                               # alpha after beta (residual charge)
    dq_lo = QRE*(1-e) - R0*(1+e); dq_hi = QRE*(1+e) - R0*(1-e)     # q at reopen minus r (no decay credited)
    FAp = A_latency(e, gA, dq_lo, dq_hi)                           # alpha (probe) right after a reopen
    Fall = (min(FAr[0], FAb[0], FAp[0]), max(FAr[1], FAb[1], FAp[1]))
    # whole doses for alpha's own fires: MARK of A ends before FIRE, ERROR irrelevant (capped), aux end after pulse end
    out['A.F_minus_markend'] = Fall[0] - hiA[1]
    out['A.auxend_minus_pulseend'] = loA[3] - 1.0
    out['B.auxend_minus_pulseend'] = loB[3] - 1.0
    blo, bhi = b0*(1-e), b0*(1+e); kn = knock_range(e, D.get('nburst', 1))
    Delta = D['Delta']
    # beta -> alpha: beta's aux cycle (MARK in READY) and pulse are over before alpha arrives
    nb = D.get('nburst', 1); sp = D.get('burst_sp', 0.0); blen = (nb-1)*sp
    out['B.burst_spacing'] = (sp - max(1.0, hiB[3])) if nb > 1 else 1.0
    out['ba.alpha_after_beta_aux'] = Delta - (blen + max(1.0, hiB[3]))
    # alpha -> beta: beta arrives after A's FIRE and lies (pulse + whole MARK) inside the refractory
    T_unk_min, _ = T_range(e, blo, bhi)
    out['ab.beta_after_FIRE'] = (Delta + loB[0]) - FAr[1]
    out['ab.beta_inside_refractory'] = FAr[0] + T_unk_min - (Delta + blen + max(1.0, hiB[1]))
    # b stays below b_max after the knock (+ one probe knock): whole doses
    out['b_below_cap'] = 1.1*(1-e) - (bhi + 2*kn[1] + knock_range(e)[1])
    # readout window: tp in [F_A + T(b_kn) , F_A + T(b_unk) - 1 - MARK-end]
    bkn_lo = blo + 2*kn[0]
    _, T_kn_max = T_range(e, bkn_lo, bkn_lo)
    tp_lo = FAr[1] + T_kn_max; tp_hi = FAr[0] + T_unk_min - max(1.0, hiA[1])
    tp = D.get('tp') or 0.5*(tp_lo + tp_hi); out['tp'] = tp; out['tp_window'] = (tp_lo, tp_hi)
    out['probe.kn_reopened_before_tp'] = tp - tp_lo
    out['probe.unk_inside_refractory'] = tp_hi - tp
    out['probe.A_aux_ready'] = tp - hiA[3]
    out['energy'] = energy_bound(e, max(gA, wB), D['auxA'])
    margins = [out['A_fire_margin'], out['B_silent_margin']]
    slacks = [v for k, v in out.items() if '.' in k] + [out['b_below_cap']]
    out['min_margin'] = min(margins); out['min_slack'] = min(slacks)
    out['ok'] = out['min_margin'] >= MU and out['min_slack'] > 0 and out['energy'] < 500
    return out
def default_design(e, b0):
    glo, ghi = gstar_range(e)
    return dict(gA=2.0*ghi/(1-e), wB=0.4*glo/(1+e), b0=b0, auxA=dict(M=46.0, Lm=20.0, Ls=1.6, Le=40.0),
                auxB=dict(M=46.0, Lm=20.0, Ls=1.6, Le=40.0), Delta=None, nburst=1)
def tuned(e, b0, nburst=1):
    D = default_design(e, b0); D['nburst'] = nburst
    loB, hiB = aux_extremes(e, D['auxB']); D['burst_sp'] = max(1.0, hiB[3]) + 0.05
    D['Delta'] = (nburst-1)*D['burst_sp'] + max(1.0, hiB[3]) + 0.05
    return D
if __name__ == "__main__":
    print("law: knock dose exists for eps < 1/9; dmin per port:", {e: round(knock_range(e)[0], 5) for e in (0.05, 0.08, 0.1, 0.105, 0.11)})
    for b0, nb in [(0.08, 1), (0.08, 2), (0.08, 4), (0.08, 8), (0.07, 1), (0.04, 1), (0.02, 1), (0.01, 1), (0.005, 1), (0.002, 1), (0.001, 1), (0.0005, 1)]:
        f = lambda e: certify(e, tuned(e, b0, nb))['ok']
        lo, hi = 0.001, 1/9 - 1e-6
        if not f(lo): print(f"b0={b0}: infeasible"); continue
        for _ in range(40):
            mid = (lo+hi)/2
            if f(mid): lo = mid
            else: hi = mid
        c = certify(lo, tuned(lo, b0, nb))
        print(f"b0={b0} knocks/port={nb}: certified eps* = {lo:.5f}; binding: {sorted(((round(float(v), 4), k) for k, v in c.items() if ('.' in k or k == 'b_below_cap')))[:2]}  tp={c['tp']:.2f}")
