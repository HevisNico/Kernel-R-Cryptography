"""Law-only quantities as functions of the box half-width eps (all 41 constants perturbed by +-eps).
G*(theta) = (q_fire - r)/h(1;a,kappa) depends only on law constants; dose d = kz (m_error - m_ready)."""
import math, itertools
from scipy.optimize import brentq
A0, K0, R0, QF0 = math.log(4), 0.5, 0.1, 1.0
KZ0, ME0, MR0 = 8.0, 0.1, 1/40
MU = 1/8000
def h(u, a=A0, k=K0): return a/(a-k)*(math.exp(-k*u) - math.exp(-a*u))
def gstar_range(e):
    v = [(QF0*(1+sq*e) - R0*(1+sr*e))/h(1, A0*(1+sa*e), K0*(1+sk*e))
         for sa, sk, sq, sr in itertools.product([-1, 1], repeat=4)]
    return min(v), max(v)
def d_range(e):
    dmin = KZ0*(1-e)*(ME0*(1-e) - MR0*(1+e)); dmax = KZ0*(1+e)*(ME0*(1+e) - MR0*(1-e))
    return dmin, dmax
def boundA(e, s=1):
    """>=0 iff a single-dose silent->fire flip with s undosed ports presented can have per-device margin MU."""
    lo, hi = gstar_range(e); dmin, _ = d_range(e)
    return math.log(math.exp(dmin)*(1-e)/(1+e)/s) - math.log(hi/lo) - 2*math.log(1+MU)
def boundAND(e, n=2):
    lo, hi = gstar_range(e)
    return math.log(n*(1-e)/(1+e)) - math.log(hi/lo) - 2*math.log(1+MU)
if __name__ == "__main__":
    print("nominal G* =", (QF0-R0)/h(1), " dose =", KZ0*(ME0-MR0))
    for e in [0.003, 0.01, 0.03, 0.05, 0.1]:
        lo, hi = gstar_range(e); dm = d_range(e)
        print(f"eps={e}: G* in [{lo:.4f},{hi:.4f}] ratio {hi/lo:.4f}; d in [{dm[0]:.4f},{dm[1]:.4f}]; "
              f"boundA(s=1) {boundA(e):+.4f}  s=2 {boundA(e,2):+.4f}  AND2(skew0) {boundAND(e):+.4f}")
    for s in [1, 2, 3]:
        print(f"eps*_A(s={s}) =", brentq(lambda e: boundA(e, s), 1e-6, 0.3, xtol=1e-12) if boundA(1e-6, s) > 0 else None)
    print("eps* AND2 (zero skew) =", brentq(boundAND, 1e-6, 0.3, xtol=1e-12))
