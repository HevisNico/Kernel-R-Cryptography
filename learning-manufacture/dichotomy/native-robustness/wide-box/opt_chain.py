import math, sys, numpy as np
from scipy.optimize import minimize_scalar, brentq
from law import gstar_range, MU
from chain import chain
def best(e, depth=4):
    glo, _ = gstar_range(e)
    f = lambda x: -chain(e, glo/(1+e)*x, depth=depth)[0]
    r = minimize_scalar(f, bounds=(0.6, 1.0), method='bounded', options={'xatol': 1e-6})
    return -r.fun, glo/(1+e)*r.x
if __name__ == "__main__":
    depth = int(sys.argv[1])
    for e in [float(x) for x in sys.argv[2:]]:
        m, g0 = best(e, depth)
        print(f"depth {depth} eps={e}: best worst margin {m:+.6f} (need >= {MU:.6f}), g0={g0:.5f}", flush=True)
        chain(e, g0, depth=depth, verbose=True)
