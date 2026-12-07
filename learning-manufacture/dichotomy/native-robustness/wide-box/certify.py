"""Exact (box-extreme) certificate of M1, per-device M2 and M4 (depth 4) for a design at half-width eps."""
import sys, math, itertools
from scipy.optimize import brentq
from law import gstar_range, d_range, h, MU
from chain import layer1, and_margins, and_out
from aux import m1_slacks
from design import DESIGNS
from m2search import check
def certify(name, e, depth=4, verbose=False):
    D = DESIGNS[name]; n = D['nports']; skew = max(D['skews'])
    out = {}
    # M2 (all reachable states x all subsets, all lesson words), per-device margin >= MU
    out['M2_ok'] = check(e, [D['g0']]*n, [D['C']]*n, n) is not None
    sil, fir, Fmin, Fmax = layer1(e, D['g0'], 1, D['C'], nhi=n)   # silent states are the undosed singletons
    if n >= 2: fir = min(fir, 2*D['g0']*(1-e)/gstar_range(e)[1] - 1)
    out['M2_silent_margin'] = sil; out['M2_fire_margin'] = fir
    s = m1_slacks(e, dict(M=D['M'], Lm=D['Lm'], Ls=D['Ls'], Le=D['Le']), Fmin, Fmax, skew, 1.1)
    out.update({k: v for k, v in s.items() if not isinstance(v, tuple)}); out['F_range'] = (Fmin, Fmax)
    lo, hi = Fmin, Fmax; m4 = 1e9
    for L in range(2, depth+1):
        sm, cm = and_margins(e, D['w'], hi - lo); m4 = min(m4, sm, cm)
        out[f'L{L}_Sin'] = hi - lo; out[f'L{L}_margins'] = (sm, cm)
        lo, hi = and_out(e, D['w'], lo, hi)
        if lo is None: m4 = -1; break
    out['M4_margin'] = m4
    m1 = min(out[k] for k in ['F_minus_markend', 'errstart_minus_F', 'reopen_minus_errend', 'auxend_minus_pulseend', 'errstart_minus_pulseend'])
    out['M1_min_slack'] = m1
    out['all_ok'] = out['M2_ok'] and min(sil, fir) >= MU and m1 > 0 and m4 >= MU
    return out
if __name__ == "__main__":
    for name in sys.argv[1:]:
        f = lambda e: (1 if certify(name, e)['all_ok'] else -1)
        lo, hi = 0.001, 0.1
        for _ in range(30):
            mid = (lo+hi)/2
            if f(mid) > 0: lo = mid
            else: hi = mid
        print(f"design {name}: certified eps* = {lo:.5f}")
        for e in [0.003, 0.01, 0.03, lo, 0.08, 0.1]:
            c = certify(name, e)
            print(f"  eps={e:.4f} ok={c['all_ok']}  M1 slacks: b {c['F_minus_markend']:+.4f} zpre {c['errstart_minus_F']:+.4f} zpost {c['reopen_minus_errend']:+.4f} readmit {c['auxend_minus_pulseend']:+.4f} es-1 {c['errstart_minus_pulseend']:+.4f} | "
                  f"M2 table ok={c['M2_ok']} margins sil {c['M2_silent_margin']:+.5f} fire {c['M2_fire_margin']:+.5f} | M4 worst {c['M4_margin']:+.5f}  F in [{c['F_range'][0]:.3f},{c['F_range'][1]:.3f}]")
