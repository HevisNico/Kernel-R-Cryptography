"""M4 law/design analysis: layer-1 learning cells feeding 2-input non-learning AND cells, depth 4.
Worst cases over the device parameters that enter main-unit timing: a, kappa (corners), q_fire - r
(extremes), per-port weights (+-eps).  Monotonicity used: crossing time is decreasing in the weights
and increasing in thr = q_fire - r; the peak is decreasing in the skew d."""
import math, itertools, numpy as np
from scipy.optimize import brentq, minimize_scalar
from law import h, gstar_range, d_range, A0, K0, R0, QF0, MU

def Hv(u, a, k):
    u = np.asarray(u, float); o = np.zeros_like(u)
    m = (u >= 0) & (u < 1); o[m] = a/(a-k)*(np.exp(-k*u[m]) - np.exp(-a*u[m]))
    m2 = u >= 1; o[m2] = h(1, a, k)*np.exp(-k*(u[m2]-1)); return o
def H1(u, a, k):
    if u < 0: return 0.0
    if u < 1: return a/(a-k)*(math.exp(-k*u) - math.exp(-a*u))
    return h(1, a, k)*math.exp(-k*(u-1))
def ak_corners(e): return [(A0*(1+sa*e), K0*(1+sk*e)) for sa in (-1, 1) for sk in (-1, 1)]
def thr_range(e): return QF0*(1-e) - R0*(1+e), QF0*(1+e) - R0*(1-e)

def lat(G, a, k, thr):
    t = thr/G
    if h(1, a, k) < t: return None
    return brentq(lambda u: h(u, a, k) - t, 0, 1, xtol=1e-14)

TT = np.linspace(0, 6, 6001)
def F2(w1, w2, d, a, k, thr):
    v = w1*Hv(TT, a, k) + w2*Hv(TT - d, a, k) - thr
    idx = np.nonzero(v >= 0)[0]
    if len(idx) == 0: return None
    j = idx[0]
    if j == 0: return 0.0
    return brentq(lambda t: w1*H1(t, a, k) + w2*H1(t-d, a, k) - thr, TT[j-1], TT[j], xtol=1e-13)
def peak2(w1, w2, d, a, k):
    v = w1*Hv(TT, a, k) + w2*Hv(TT - d, a, k); j = int(np.argmax(v))
    r = minimize_scalar(lambda t: -(w1*H1(t, a, k) + w2*H1(t-d, a, k)), bounds=(TT[max(j-1,0)], TT[j+1]),
                        method='bounded', options={'xatol': 1e-12})
    return max(-r.fun, v[j])

def layer1(e, g0, n=1, C=None, nhi=1):
    """learning cell: silent level g0 (n undosed ports presented), fired level g0 e^d (one port).
    Returns worst silent margin, worst fire margin, latency range (exact over the box)."""
    dmin, dmax = d_range(e); glo, ghi = gstar_range(e); tl, th = thr_range(e)
    sil = glo/(n*g0*(1+e)) - 1
    C = 1e9 if C is None else C
    flo = min(g0*(1-e)*math.exp(dmin), C*(1-e)); fhi = nhi*min(g0*(1+e)*math.exp(dmax), C*(1+e))
    fir = flo/ghi - 1
    Lmin = min(lat(fhi, a, k, tl) for a, k in ak_corners(e))
    Ls = [lat(flo, a, k, th) for a, k in ak_corners(e)]
    Lmax = 1.0 if any(L is None for L in Ls) else max(Ls)
    return sil, fir, Lmin, Lmax

def and_margins(e, w, S):
    tl, th = thr_range(e); sm = cm = 1e9
    for a, k in ak_corners(e):
        sm = min(sm, tl/(w*(1+e)*h(1, a, k)) - 1)
        cm = min(cm, peak2(w*(1-e), w*(1-e), S, a, k)/th - 1)
    return sm, cm
def and_out(e, w, lo, hi, nd=31):
    tl, th = thr_range(e); S = hi - lo; tmin = 1e9; tmax = -1e9
    for a, k in ak_corners(e):
        F = F2(w*(1+e), w*(1+e), 0.0, a, k, tl); tmin = min(tmin, lo + F)
        for d in (np.linspace(0, S, nd) if S > 0 else [0.0]):
            for w1, w2 in [(w*(1-e), w*(1-e))]:
                F = F2(w1, w2, d, a, k, th)
                if F is None: return None, None
                tmax = max(tmax, hi - d + F)
    return tmin, tmax
def best_w(e, S):
    """weight equalising the AND's single-input and both-input margins at skew S."""
    f = lambda w: (lambda m: m[0] - m[1])(and_margins(e, w, S))
    glo, _ = gstar_range(e)
    w = brentq(f, 0.3*glo, 1.2*glo, xtol=1e-10); return w, and_margins(e, w, S)

def chain(e, g0, ws=None, depth=4, verbose=False, n=1, C=None, nhi=1):
    sil, fir, lo, hi = layer1(e, g0, n, C, nhi); m = min(sil, fir); rows = [dict(layer=1, lo=lo, hi=hi, m1=sil, m2=fir)]
    for L in range(2, depth+1):
        if ws is None: w, (sm, cm) = best_w(e, hi - lo)
        else: w = ws[L-2]; sm, cm = and_margins(e, w, hi - lo)
        m = min(m, sm, cm)
        lo2, hi2 = and_out(e, w, lo, hi)
        rows.append(dict(layer=L, w=w, Sin=hi-lo, m1=sm, m2=cm, lo=lo2, hi=hi2))
        if lo2 is None: m = min(m, -1); break
        lo, hi = lo2, hi2
    if verbose:
        for r in rows: print("   ", {k: (round(v, 5) if isinstance(v, float) else v) for k, v in r.items()})
    return m, rows
