"""Choose per-port aux design (M, L_m, L_s, L_e) maximising the worst M1 slack at box eps, given the
learning cell's FIRE-latency range [Fmin, Fmax] (from chain.layer1) and the lesson skew."""
import sys, math, numpy as np
from scipy.optimize import minimize
from aux import NOM, m1_slacks, energy_bound
KEYS = ['F_minus_markend', 'errstart_minus_F', 'reopen_minus_errend', 'auxend_minus_pulseend', 'errstart_minus_pulseend']
def opt(e, Fmin, Fmax, C, skew=0.0, bhi=1.1, x0=None):
    def unpack(x): return dict(M=NOM['M']*math.exp(x[0]), Lm=NOM['Lm']*math.exp(x[1]), Ls=NOM['Ls']*math.exp(x[2]), Le=NOM['Le']*math.exp(x[3]))
    def f(x):
        D = unpack(x)
        if energy_bound(e, C, D) >= 480: return 10.0
        try: s = m1_slacks(e, D, Fmin, Fmax, skew, bhi)
        except Exception: return 10.0
        return -min(s[k] for k in KEYS)
    best = None
    for s0 in ([x0] if x0 is not None else []) + [[0, 0, 0, 0], [0.3, 0.7, -0.2, 0.7], [0.2, 1.0, -0.1, 1.0]]:
        r = minimize(f, s0, method='Nelder-Mead', options=dict(xatol=1e-4, fatol=1e-6, maxiter=500))
        if best is None or r.fun < best.fun: best = r
    D = unpack(best.x); return D, m1_slacks(e, D, Fmin, Fmax, skew, bhi), energy_bound(e, C, D)
if __name__ == "__main__":
    from chain import layer1
    from edge2 import design
    e = float(sys.argv[1]); nhi = int(sys.argv[2]); skew = float(sys.argv[3]) if len(sys.argv) > 3 else 0.0
    bhi = float(sys.argv[4]) if len(sys.argv) > 4 else 1.1
    g0, C, ws = design(e)
    sil, fir, Fmin, Fmax = layer1(e, g0, 1, C, nhi)
    D, s, W = opt(e, Fmin, Fmax, C, skew, bhi)
    print(f"eps={e} fan-in={nhi} skew={skew} b<= {bhi}: F in [{Fmin:.4f},{Fmax:.4f}] g0={g0:.5f} C={C:.5f}")
    print("  design:", {k: round(v, 4) for k, v in D.items()}, " energy bound", round(W, 1))
    print("  slacks:", {k: (round(v, 4) if isinstance(v, float) else tuple(round(x, 4) for x in v)) for k, v in s.items()})
