"""T4b: corrected spread propagation (min over skew of F, box variation per cell), OR layers,
3-input AND margin, and event-exact validation of the 2-input coincidence cell."""
import math, json, numpy as np
from scipy.optimize import brentq
from pcell import nominal, hfun, perturb, Cell
from ana import Gstar, fire_time, Hvec
from t1_ana import sample
from t4 import lat, peak_ratio, peak3
P0 = nominal(); out = {}
S1 = 0.6868  # layer-1 spread, +-0.3% box (t4.txt)

def F2(P, w1, w2, d):
    F, _ = fire_time(P, [w1, w2], [0.0, d]); return F

def and_layer(Ps, mu, S, nd=41):
    """Ps: param points (one per cell variant). weight w = G*_nom(1-mu) fabricated, cell params vary.
    returns S_out, worst coincident margin, worst single margin over Ps."""
    w = Gstar(P0)*(1-mu); Tmax = -1e9; Fmin = 1e9; cm = 1e9; sm = 1e9
    for P in Ps:
        G_ = Gstar(P)
        sm = min(sm, (G_ - w)/G_)                       # single input silent margin
        cm = min(cm, peak_ratio(P, S)*w/G_ - 1)          # both at worst skew S
        for d in np.linspace(0, S, nd):
            F = F2(P, w, w, d)
            if F is None: return None, cm, sm
            Tmax = max(Tmax, F - d); Fmin = min(Fmin, F)
    return S + Tmax - Fmin, cm, sm

def or_layer(Ps, w_or, S):
    """OR cell, weight w_or: fires on either input. worst spread out."""
    Lmax = -1e9; Fmin = 1e9; m = 1e9
    for P in Ps:
        G_ = Gstar(P); m = min(m, w_or/G_ - 1)
        Lmax = max(Lmax, lat(P, w_or))
        for d in np.linspace(0, S, 21): Fmin = min(Fmin, F2(P, w_or, w_or, d))
    return S + Lmax - Fmin, m

for eps in [0.003, 0.1]:
    Ps = [P0] + [perturb(P0, e) for e in sample(eps, 40, 21) + sample(eps, 40, 22, vertex=True)]
    print(f"=== box ±{eps*100}% (81 cell variants per layer)")
    res = {}
    for mu in [0.03, 0.1, 0.2, 0.27]:
        S = S1 if eps == 0.003 else 0.959; rows = []
        for dpt in range(2, 5):
            So, cm, sm = and_layer(Ps, mu, S)
            rows.append((dpt, S, cm, sm, So))
            if So is None: break
            S = So
        res[mu] = rows
        print(f" AND chain mu={mu}: " + " | ".join(f"d{r[0]} S_in={r[1]:.3f} coinc={100*r[2]:+.1f}% single={100*r[3]:+.1f}% S_out={r[4] if r[4] is None else round(r[4],3)}" for r in rows))
    # mixed: race -> AND -> OR -> readout(AND2 or 1-input)
    for w_or in [2.5, 4.0]:
        S = S1 if eps == 0.003 else 0.959
        S2, cm2, sm2 = and_layer(Ps, 0.2, S)
        S3_, m3 = or_layer(Ps, w_or, S2) if S2 else (None, None)
        S4, cm4, sm4 = and_layer(Ps, 0.2, S3_) if S3_ else (None, None, None)
        print(f" race->AND(mu=.2)->OR(w={w_or})->AND2(mu=.2): spreads {S:.3f} -> {S2} -> {S3_} -> {S4}; margins AND {cm2:+.3f}/{sm2:+.3f}, OR {m3}, readout {cm4}/{sm4}")
    out[eps] = {str(k): v for k, v in res.items()}

# 3-input AND margins vs spread (nominal): coincident triple worst arrangement vs best aligned pair
print("=== 3-input AND (nominal): best two-sided margin vs arrival spread S")
for S in [0.0, 0.3, 0.687, 1.0, 1.3, 1.5]:
    trip = min(peak3(P0, o) for o in [[0, 0, S], [0, S, S], [0, S/2, S]])
    pair = 2.0
    # weight w: pair silent: 2w h1 < thr -> w/G* < 1/2 ; triple fires: trip*w/G* >= 1. best symmetric margin:
    x = 2/(pair + trip)  # w/G* such that 1 - pair*x/... choose x with pair*x = 1-m, trip*x = 1+m
    m = (trip - pair)/(trip + pair)
    print(f"  S={S}: triple worst peak ratio {trip:.4f}, aligned pair 2.0 -> best margin {100*m:.2f}%")

# event-exact validation: 2-input AND cell, w = G*(1-0.2) on ports 0,1, skews
print("=== event-exact check of 2-input coincidence cell (nominal)")
w = Gstar(P0)*0.8; z = [math.log(w), math.log(w), math.log(0.3)]
Pn = dict(P0); Pn['C'] = [w, w, 4.0]   # non-learning ports: cap = initial gain
for d in [0, 0.2, 0.5, 0.687, 1.0, 2.0, 3.0]:
    c = Cell(Pn, list(z)); c.deliver(0, 1.0); c.deliver(1, 1.0 + d); c.quiesce()
    Fa = F2(P0, w, w, d)
    print(f"  skew {d}: sim fire {[round(f-1,6) for f in c.fires]}, analytic {None if Fa is None else round(Fa,6)}; dz {np.round(c.z-np.array(z),9)}, db/0.1 {round((c.b-P0['b0'])/0.1,4)}")
c = Cell(Pn, list(z)); c.deliver(0, 1.0); c.quiesce(); print("  single input:", c.fires, "dz", np.round(c.z-np.array(z), 9))
