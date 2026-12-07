"""Max-eps design for M2(per-device)+M4: put every silent-side margin exactly at MU (largest weights),
then the binding quantity is the worst fire-side margin through depth 4.  Bisect eps."""
import sys, math
from scipy.optimize import brentq
from law import gstar_range, h, MU
from chain import chain, thr_range, ak_corners
def edge_design(e, depth=4):
    glo, _ = gstar_range(e)
    g0 = glo/((1+e)*(1+1.001*MU))                # silent margin exactly MU
    tl, _ = thr_range(e); h1max = max(h(1, a, k) for a, k in ak_corners(e))
    w = tl/((1+e)*h1max*(1+1.001*MU))            # AND single-input margin exactly MU (= g0)
    return g0, [w]*(depth-1)
CAP = True
def worst(e, depth=4):
    g0, ws = edge_design(e, depth)
    from law import d_range
    C = g0*math.exp(d_range(e)[0]) if CAP else None   # cap at the weakest one-dose level: clips the fast side
    m, rows = chain(e, g0, ws, depth=depth, C=C); return m, rows, g0, ws
if __name__ == "__main__":
  for CAP in (False, True):
    print("=== cap on learning port:", CAP)
    for depth in [1, 2, 3, 4, 5, 6]:
        f = lambda e: worst(e, depth)[0] - MU
        lo, hi = 1e-3, 0.0814
        if f(hi) > 0: print("depth", depth, "eps* >=", hi); continue
        es = brentq(f, lo, hi, xtol=1e-6)
        print(f"depth {depth}: eps* = {es:.5f}", flush=True)
    for e in [0.03, 0.07]:
        m, rows, g0, ws = worst(e)
        print(f"eps={e}: worst margin {m:+.5f}, g0=w={g0:.5f}")
        for r in rows: print("   ", {k: (round(float(v), 5) if v is not None and not isinstance(v, int) else v) for k, v in r.items()})
