"""Semi-analytic event times for one cell started at rest (q=r, m=rm, aux READY) receiving
canonical pulses on ports at offsets s_i. Exact closed forms of the CELL.md ODEs:
READY: q-r = sum g_i H(t-s_i); aux READY: m-rm = M_i h(u) (u<1) ; MARK/SILENT/ERROR: exponential decays.
Fire time found by dense evaluation + brentq on the closed form."""
import math, numpy as np
from scipy.optimize import brentq
from pcell import hfun, nominal, keys, perturb

def Hvec(u, a, k):
    u = np.asarray(u, float); out = np.zeros_like(u)
    m1 = (u >= 0) & (u < 1); out[m1] = a/(a-k)*(np.exp(-k*u[m1]) - np.exp(-a*u[m1]))
    m2 = u >= 1; out[m2] = hfun(1, a, k) * np.exp(-k*(u[m2]-1))
    return out

def mark_onset(P, i):
    a, k = P['a'], P['kappa']; tgt = (P['m_mark'][i] - P['rm']) / P['M'][i]
    if hfun(1, a, k) < tgt: return None
    return brentq(lambda u: hfun(u, a, k) - tgt, 0, 1, xtol=1e-14)

def aux_times(P, i):
    """offsets (after pulse onset) of MARK start/end, ERROR start/end for port i."""
    u0 = mark_onset(P, i)
    if u0 is None: return None
    me = u0 + math.log(P['m_mark'][i]/P['m_silent'][i]) / P['Lm'][i]
    es = me + math.log(P['m_silent'][i]/P['m_error'][i]) / P['Ls'][i]
    ee = es + math.log(P['m_error'][i]/P['m_ready'][i]) / P['Le'][i]
    return u0, me, es, ee

def dose(P, i): return P['kz'] * (P['m_error'][i] - P['m_ready'][i])
def Gstar(P): return (P['q_fire'] - P['r']) / hfun(1, P['a'], P['kappa'])

def fire_time(P, gs, offs, tgrid=None):
    """first t>=0 with q(t) >= q_fire; None if none.  gs, offs: arrays for pulsed ports."""
    a, k = P['a'], P['kappa']; thr = P['q_fire'] - P['r']
    T = max(offs) + 1.0
    t = np.linspace(0, T, 4001) if tgrid is None else tgrid
    f = lambda tt: sum(g * Hvec(np.array([tt - s]), a, k)[0] for g, s in zip(gs, offs)) - thr
    vals = sum(g * Hvec(t - s, a, k) for g, s in zip(gs, offs)) - thr
    idx = np.nonzero(vals >= 0)[0]
    if len(idx) == 0:
        # check max precisely near peaks (q peaks only at pulse ends s_i+1 or interior); refine grid max
        j = int(np.argmax(vals)); lo = t[max(j-1, 0)]; hi = t[min(j+1, len(t)-1)]
        from scipy.optimize import minimize_scalar
        r = minimize_scalar(lambda tt: -f(tt), bounds=(lo, hi), method='bounded', options={'xatol': 1e-13})
        if -r.fun < 0: return None, -r.fun
        hi = r.x; lo = t[max(j-1, 0)]
        return brentq(f, lo, hi, xtol=1e-14), 0.0
    j = idx[0]
    if j == 0: return 0.0, 0.0
    return brentq(f, t[j-1], t[j], xtol=1e-14), 0.0

def predict(P, S, gs, offs, b):
    """Return dict: fire time (rel.), per-port dz, db predictions, slacks."""
    F, _ = fire_time(P, gs, offs)
    res = dict(F=F, dz={}, db={}, slack={})
    for i, s in zip(S, offs):
        u0, me, es, ee = aux_times(P, i)
        res.setdefault('auxend_minus_pulseend', []).append(ee - 1.0)
        if F is None:
            continue
        R = F + math.log(P['q_fire']/P['q_fast'])/P['a'] + math.log(P['q_fast']/P['q_reopen'])/b
        res['R'] = R
        res['slack'][i] = dict(F_minus_markend=F - (s+me), errstart_minus_F=(s+es) - F, R_minus_errend=R - (s+ee),
                               F_minus_arrival=F - s)
    return res
