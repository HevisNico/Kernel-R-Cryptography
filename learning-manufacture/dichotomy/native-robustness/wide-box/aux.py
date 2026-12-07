"""M1 timing slacks of a learning cell from the aux closed forms, exact box extremes by corners of the
11 parameters that enter (M, L_m, L_s, L_e, m_mark, m_silent, m_error, m_ready, r_m, a, kappa).
Design: per-port M, L_m, L_s, L_e (CELL.md 'per-port parameters').  Event offsets after pulse onset:
 u0: M h(u0) = m_mark - r_m ; me = u0 + ln(m_mark/m_silent)/L_m ; es = me + ln(m_silent/m_error)/L_s ;
 ee = es + ln(m_error/m_ready)/L_e.   Reopen after FIRE F: R = F + ln(q_fire/q_fast)/a + ln(q_fast/q_reopen)/b."""
import math, itertools, numpy as np
from scipy.optimize import brentq
from law import h, A0, K0
NOM = dict(M=(1-1/40)/h(1/50), Lm=math.log(5/4)/(1/50), Ls=math.log(8)/(53/50), Le=math.log(4)/(3/20))
def times(M, Lm, Ls, Le, mk, ms, me_, mr, rm, a, k):
    tgt = (mk - rm)/M
    if h(1, a, k) < tgt: return None
    u0 = brentq(lambda u: h(u, a, k) - tgt, 0, 1, xtol=1e-14)
    t_me = u0 + math.log(mk/ms)/Lm; t_es = t_me + math.log(ms/me_)/Ls; t_ee = t_es + math.log(me_/mr)/Le
    return u0, t_me, t_es, t_ee
def aux_extremes(e, D):
    lo = [1e9]*4; hi = [-1e9]*4
    base = [D['M'], D['Lm'], D['Ls'], D['Le'], 1.0, 0.8, 0.1, 1/40, 1/40, A0, K0]
    for s in itertools.product([-1, 1], repeat=11):
        t = times(*[b*(1+si*e) for b, si in zip(base, s)])
        if t is None: return None
        lo = [min(x, y) for x, y in zip(lo, t)]; hi = [max(x, y) for x, y in zip(hi, t)]
    return lo, hi
def reopen_min_after_F(e, bhi):
    """min over box of ln(q_fire/q_fast)/a + ln(q_fast/q_reopen)/b, b <= bhi (b_max is itself +-eps)."""
    return math.log(4*(1-e)/(1+e))/(A0*(1+e)) + math.log(2.5*(1-e)/(1+e))/(bhi*(1+e))
def energy_bound(e, C, D):
    """CELL.md work bound (3C+3M+1)a + 1.1 + 4.5 L_m + 2.4 L_e at box max; must be < 500."""
    u = 1+e; return (3*C*u + 3*D['M']*u + 1)*A0*u + 1.1 + 4.5*D['Lm']*u + 2.4*D['Le']*u
def m1_slacks(e, D, Fmin, Fmax, skew=0.0, bhi=1.1):
    lo, hi = aux_extremes(e, D)
    return dict(F_minus_markend=Fmin - (skew + hi[1]),        # no b from any MARK of the lesson
                errstart_minus_F=lo[2] - (Fmax + skew),        # no z before FIRE (ERROR of last pulse... earliest pulse at 0)
                reopen_minus_errend=Fmin + reopen_min_after_F(e, bhi) - (skew + hi[3]),
                auxend_minus_pulseend=lo[3] - 1.0,
                errstart_minus_pulseend=lo[2] - (1.0 + skew),   # silent runs: no z growth while any pulse of the lesson is active
                me=(lo[1], hi[1]), es=(lo[2], hi[2]), ee=(lo[3], hi[3]))
