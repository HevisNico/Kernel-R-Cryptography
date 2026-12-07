"""eps* for M2(per-device)+M4(depth 4) for the 'single-port flip' learning cell with fan-in n:
g_i = G*min/((1+eps)(1+MU)) on every port, cap C_i = g_i e^{d_min}; every singleton learns in one
dose, every subset of size >= 2 fires from birth.  Fastest firing state: all n ports capped."""
import math
from scipy.optimize import brentq
from law import gstar_range, d_range, h, MU
from chain import chain, thr_range, ak_corners
def design(e, depth=4):
    glo, _ = gstar_range(e); g0 = glo/((1+e)*(1+1.001*MU))
    tl, _ = thr_range(e); h1max = max(h(1, a, k) for a, k in ak_corners(e))
    w = tl/((1+e)*h1max*(1+1.001*MU))
    C = g0*math.exp(d_range(e)[0])   # clips only the fast side (a lower cap would weaken the slowest fire)
    return g0, C, [w]*(depth-1)
def worst(e, depth=4, nhi=1, cap=True):
    g0, C, ws = design(e, depth)
    m, rows = chain(e, g0, ws, depth=depth, C=C if cap else None, nhi=nhi)
    if nhi >= 2:   # pair at birth must fire: 2 g0 (1-e) >= G*max (1+MU)
        m = min(m, 2*g0*(1-e)/gstar_range(e)[1] - 1)
    return m, rows
if __name__ == "__main__":
    for nhi in [1, 2, 3]:
        for depth in [1, 2, 3, 4]:
            f = lambda e: worst(e, depth, nhi)[0] - MU
            es = brentq(f, 1e-3, 0.0814, xtol=1e-6) if f(0.0814) < 0 else 0.0814
            print(f"fan-in {nhi} (all subsets): depth {depth}: eps* = {es:.5f}", flush=True)
