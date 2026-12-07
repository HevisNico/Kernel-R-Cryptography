"""Task 1: failure mechanisms of the NOMINAL design vs box half-width eps (exact box extremes)."""
import math, itertools, numpy as np
from scipy.optimize import brentq
from law import gstar_range, d_range, h, MU, A0, K0
from aux import NOM, aux_extremes, reopen_min_after_F
from chain import lat, ak_corners, thr_range, peak2, and_margins, and_out
from m2search import check
def L_fast(e, Gmax):  # earliest FIRE of the cell over the box when the largest grid sum is Gmax (nominal)
    tl, _ = thr_range(e); return min(lat(Gmax*(1+e), a, k, tl) for a, k in ak_corners(e))
print("(a) partial b dose: slack_a(eps) = L_min(3C(1+eps)) - [skew + markend_max(eps)]")
for e in [0.003, 0.01, 0.03, 0.05, 0.1]:
    lo, hi = aux_extremes(e, NOM); Lf = L_fast(e, 12.0)
    print(f"  eps={e}: L_min={Lf:.4f}  markend in [{lo[1]:.4f},{hi[1]:.4f}]  slack(skew0)={Lf-hi[1]:+.4f} slack(skew .01)={Lf-hi[1]-0.01:+.4f}")
f = lambda e, s: L_fast(e, 12.0) - aux_extremes(e, NOM)[1][1] - s
for s in [0.0, 1e-3, 1e-2]: print(f"  zero crossing (skew {s}): eps_a = {brentq(lambda e: f(e, s), 1e-4, 0.3):.4f}")
# decomposition at 10%: which parameters move L_min down and markend up (one-at-a-time at the box edge)
e = 0.1; lo, hi = aux_extremes(0.0, NOM); me0 = hi[1]; L0 = L_fast(0.0, 12.0)
print(f"  nominal: L(12)={L0:.4f}, markend={me0:.4f}; at the worst corner of +-10%: L={L_fast(0.1,12):.4f} ({(L_fast(0.1,12)/L0-1)*100:+.1f}%), markend={aux_extremes(0.1,NOM)[1][1]:.4f} ({(aux_extremes(0.1,NOM)[1][1]/me0-1)*100:+.1f}%)")
from aux import times
base = dict(M=NOM['M'], Lm=NOM['Lm'], Ls=NOM['Ls'], Le=NOM['Le'], mk=1.0, ms=0.8, me_=0.1, mr=1/40, rm=1/40, a=A0, k=K0)
order = ['M', 'Lm', 'Ls', 'Le', 'mk', 'ms', 'me_', 'mr', 'rm', 'a', 'k']
print("  one-at-a-time +-10% effect on MARK end (abs):")
for p in ['M', 'Lm', 'mk', 'ms', 'rm', 'a', 'k']:
    v = []
    for s in (-1, 1):
        b = dict(base); b[p] *= (1+s*0.1); v.append(times(*[b[o] for o in order])[1] - me0)
    print(f"     {p}: {v[0]:+.4f} / {v[1]:+.4f}")
print("  one-at-a-time +-10% effect on L(G=12):")
for name, fn in [('C (G=3C)', lambda s: lat(12*(1+s*0.1), A0, K0, 0.9)), ('q_fire', lambda s: lat(12, A0, K0, 1+s*0.1-0.1)),
                 ('r', lambda s: lat(12, A0, K0, 0.9-s*0.01)), ('a', lambda s: lat(12, A0*(1+s*0.1), K0, 0.9)), ('kappa', lambda s: lat(12, A0, K0*(1+s*0.1), 0.9))]:
    print(f"     {name}: {fn(-1)-L0:+.4f} / {fn(1)-L0:+.4f}")

print("\n(b) partial z dose in a FIRE run: slack_b = errstart_min(eps) - F_max(eps); F_max -> 1 (pulse end) once a grid state can sit at threshold")
for e in [0.003, 0.01, 0.03, 0.05, 0.06, 0.08, 0.1]:
    lo, hi = aux_extremes(e, NOM); print(f"  eps={e}: errstart in [{lo[2]:.4f},{hi[2]:.4f}]")
print(f"  errstart_min = 1 at eps = {brentq(lambda e: aux_extremes(e, NOM)[0][2]-1.0, 1e-3, 0.2):.4f}")
print("  F(G) near threshold: L(G*(1+x)) for x=", [(x, round(lat(1.6138685*(1+x), A0, K0, 0.9), 4)) for x in [1/8000, 0.001, 0.01, 0.03, 0.0823]])

print("\n(c) M2 for the nominal grid (g0 = .3,1.2,.3, C = 4, all subsets, all lesson words)")
g0 = [0.3, 1.2, 0.3]; C = [4.0]*3
def ok(e, det):
    from m2search import check as chk
    import m2search
    return chk(e, g0, C, 3) is not None if det else None
# sign constancy ignoring cap determinism: reuse t2-style ranges
from law import d_range as dr
def m2_sign_margin(e):
    dmin, dmax = dr(e); glo, ghi = gstar_range(e); K = [5, 3, 5]; worst = 1e9
    for n in (1, 2, 3):
        for S in itertools.combinations(range(3), n):
            for ks in itertools.product(*[range(K[i]+1) for i in S]):
                lo = sum(min(g0[i]*(1-e)*math.exp(k*dmin), C[i]*(1-e)) for i, k in zip(S, ks))
                hi = sum(min(g0[i]*(1+e)*math.exp(k*dmax), C[i]*(1+e)) for i, k in zip(S, ks))
                m = max(lo/ghi - 1, glo/hi - 1)     # per-device margin guaranteed over the box (>0 => sign constant)
                worst = min(worst, m)
    return worst
for e in [0.003, 0.005, 0.008, 0.01, 0.03, 0.1]: print(f"  eps={e}: worst guaranteed per-device margin {m2_sign_margin(e):+.5f}")
print(f"  per-device margin >= 1/8000 holds up to eps = {brentq(lambda e: m2_sign_margin(e)-MU, 1e-4, 0.05):.5f}")
print("  cap contact of port 1 at k=2 (g=3.984 vs C=4) becomes box-dependent at eps >= %.5f" % brentq(lambda e: 1.2*(1+e)*math.exp(2*dr(e)[1]) - 4*(1-e), 0, 0.01))

print("\n(d) M4 (AND chain): both-input margin needs rho(S) >= R*(1+e)/(1-e) with single-input silent; S grows each layer")
TT = np.linspace(0, 4, 4001)
def rho(S, a=A0, k=K0): return peak2(1, 1, S, a, k)/h(1, a, k)
for e in [0.003, 0.03, 0.05, 0.1]:
    glo, ghi = gstar_range(e); need = (ghi/glo)*(1+e)/(1-e)*(1+MU)**2
    Sc = (brentq(lambda S: rho(S) - need, 0, 4) if rho(4) < need else float("inf")) if need < 2 else 0.0
    print(f"  eps={e}: required rho = {need:.4f} -> max tolerable input spread S_crit ~ {Sc:.3f} (nominal a,kappa)")

# per-layer growth of spread for the best AND weight at +-10% and the nominal layer-1 range
from chain import best_w
e = 0.1; lo, hi = 0.0409, 1.0   # nominal-design layer-1 latency range at +-10% (fastest grid state .. pulse end)
for L in (2, 3, 4):
    try:
        w, (sm, cm) = best_w(e, hi - lo)
    except Exception as ex:
        print(f"  layer {L}: input spread {hi-lo:.3f}: no weight gives both margins >= 0"); break
    print(f"  layer {L}: input spread {hi-lo:.3f}: best equalised margin {sm:+.4f} (w={w:.4f})")
    lo2, hi2 = and_out(e, w, lo, hi)
    if lo2 is None: print("    (some coincident pair stays silent)"); break
    lo, hi = lo2, hi2
