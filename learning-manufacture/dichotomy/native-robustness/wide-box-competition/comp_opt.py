"""Optimise aux (ports 0 and 1 of the guarded learners, and F) and t0 for the composition race at eps (b <= b_max)."""
import sys, math, numpy as np
from scipy.optimize import minimize
from comp import design, certify
def run(e, x0=None):
    def unpack(x):
        A = dict(M=46.0*math.exp(x[0]), Lm=20.0*math.exp(x[1]), Ls=1.6*math.exp(x[2]), Le=40.0*math.exp(x[3]))
        return A, x[4]
    def f(x):
        A, t0 = unpack(x)
        try:
            D = design(e, t0=t0, aux0=A, aux1=A); c = certify(e, D)
        except Exception: return 10.0
        if c['energy'] >= 480: return 10.0
        return -min(c['min_slack'], 100*(c['min_margin'] - 1.0001e-4))
    best = None
    for s in ([x0] if x0 is not None else []) + [[0, 0, 0, 0, 0.6], [0, 0.5, 0.3, 0, 0.7], [0, 0, 0.5, 0.5, 0.75]]:
        r = minimize(f, s, method='Nelder-Mead', options=dict(xatol=1e-3, fatol=1e-5, maxiter=300))
        if best is None or r.fun < best.fun: best = r
    A, t0 = unpack(best.x); D = design(e, t0=t0, aux0=A, aux1=A); return D, certify(e, D), best.x
if __name__ == "__main__":
    for e in map(float, sys.argv[1:]):
        D, c, x = run(e)
        print(f"eps={e}: ok={c['ok']} min slack {c['min_slack']:+.4f} min margin {c['min_margin']:.2e} t0={D['t0']:.4f} aux={ {k: round(v, 3) for k, v in D['aux0'].items()} } energy {c['energy']:.0f} x={np.round(x,4).tolist()}", flush=True)
        print("    binding:", sorted(((round(v, 4), k) for k, v in c.items() if isinstance(v, float) and '.' in k))[:4])
