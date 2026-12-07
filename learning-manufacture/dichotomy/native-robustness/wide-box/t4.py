"""T4: latency vs G, and arrival-time spread through coincidence chains of depth 1..4."""
import math, itertools, json, numpy as np
from scipy.optimize import brentq
from pcell import nominal, hfun, perturb, keys
from ana import Gstar, dose, fire_time, Hvec
from t1_ana import grid_levels, SUBSETS, sample
P0 = nominal()
out = {}

def lat(P, G):
    thr = (P['q_fire'] - P['r']) / G; a, k = P['a'], P['kappa']
    if hfun(1, a, k) < thr: return None
    return brentq(lambda u: hfun(u, a, k) - thr, 0, 1, xtol=1e-14)

def firing_G(P):
    lv = [grid_levels(P, i) for i in range(3)]; Gs = set()
    for S in SUBSETS:
        for c in itertools.product(*[lv[i] for i in S]):
            G = sum(math.exp(x[1]) for x in c)
            if G >= Gstar(P): Gs.add(round(G, 12))
    return sorted(Gs)

# --- 1. latency function and layer-1 (learning cell) spread
print("latency L(G) from rest (nominal):")
for G in [1.62, 1.7, 1.75, 2, 3, 4, 6, 8, 12]: print(f"  G={G:5}: L={lat(P0, G):.4f}")
Gf = firing_G(P0); Ls = [lat(P0, G) for G in Gf]
print(f"nominal reachable firing G: {len(Gf)} values in [{Gf[0]:.4f}, {Gf[-1]:.4f}]; latency in [{min(Ls):.4f}, {max(Ls):.4f}], spread {max(Ls)-min(Ls):.4f}")
gaps = np.diff(sorted(Ls)); print(f"  smallest latency gap between distinct grid G: {gaps.min():.2e}")
out['L1'] = dict(Gmin=Gf[0], Gmax=Gf[-1], Lmax=max(Ls), Lmin=min(Ls), spread=max(Ls)-min(Ls))
for eps in [0.003, 0.1]:
    lo, hi = 1e9, -1e9
    for e in [{}] + sample(eps, 300, 11) + sample(eps, 300, 12, vertex=True):
        P = perturb(P0, e)
        for G in firing_G(P):
            L = lat(P, G); lo = min(lo, L); hi = max(hi, L)
    print(f"  box ±{eps*100}%: layer-1 latency range over grid x box [{lo:.4f}, {hi:.4f}] spread {hi-lo:.4f}")
    out[f'L1_{eps}'] = dict(lo=lo, hi=hi, spread=hi-lo)

# --- 2. coincidence (2-input AND, fixed weight w per port; non-learning cell: cap = initial gain)
def F2(P, w, d):  # fire time relative to first input, inputs at 0 and d, weights w
    F, _ = fire_time(P, [w, w], [0.0, d]); return F
def peak_ratio(P, d):  # max_t [H(t)+H(t-d)] / h(1)
    a, k = P['a'], P['kappa']; t = np.linspace(0, d+1.5, 20001)
    return (Hvec(t, a, k) + Hvec(t-d, a, k)).max() / hfun(1, a, k)
print("two-input peak ratio (both, skew d) / (single):")
for d in [0, 0.25, 0.5, 1, 1.5, 2, 3, 4, 6]: print(f"  d={d}: {peak_ratio(P0, d):.4f}  (1+e^-kd = {1+math.exp(-0.5*d):.4f})")
# three-input AND: three coincident with spread S vs two aligned
def peak3(P, offs):
    a, k = P['a'], P['kappa']; t = np.linspace(0, max(offs)+1.5, 20001)
    return sum(Hvec(t-o, a, k) for o in offs).max() / hfun(1, a, k)
S3 = brentq(lambda S: peak3(P0, [0, 0, S]) - 2.0, 0.01, 5)
print(f"3-input AND (any 2 aligned must stay silent): fails once arrival spread S >= {S3:.3f}")
out['and3_Smax'] = S3

def chain(P, S1, mu, depth=4, design='AND2'):
    """Propagate worst-case arrival spread through `depth` layers of 2-input AND cells.
    weight w chosen to put single input at relative margin mu below threshold: w = G*(1-mu).
    Returns per-depth (S_in, window_needed, coincident margin at S_in, S_out)."""
    G_ = Gstar(P); w = G_ * (1 - mu); rows = []; S = S1
    thr_ratio = 1 / (1 - mu)            # both-inputs peak ratio needed
    for dpt in range(2, depth+1):
        pr = peak_ratio(P, S); cm = pr * (1 - mu) - 1   # relative margin of coincident fire at worst skew
        if cm <= 0: rows.append(dict(depth=dpt, S_in=S, coinc_margin=cm, S_out=None)); break
        F0 = F2(P, w, 0.0)
        ds = np.linspace(0, S, 41); T2max = max(F2(P, w, d) - d for d in ds)
        Sout = S + T2max - F0
        rows.append(dict(depth=dpt, S_in=S, coinc_margin=cm, single_margin=mu, F0=F0, T2max=T2max, S_out=Sout)); S = Sout
    return rows

print("\nchain of 2-input AND cells (depth 1 = learning layer, spread S1); per-layer weight w = G*(1-mu)")
S1 = out['L1_0.003']['spread']
out['chains'] = {}
for mu in [0.02, 0.05, 0.1, 0.15, 0.2, 0.25]:
    rows = chain(P0, S1, mu)
    out['chains'][mu] = rows
    print(f" mu={mu}: " + " | ".join(f"d{r['depth']}: S_in={r['S_in']:.3f} coinc.margin={100*r['coinc_margin']:.1f}% S_out={(r['S_out'] if r['S_out'] else float('nan')):.3f}" for r in rows))

# best symmetric margin per depth: choose mu to maximise min(mu, coinc margin) along the chain
def best(P, S1, depth):
    best = (-1, None)
    for mu in np.linspace(0.005, 0.3, 60):
        rows = chain(P, S1, mu, depth)
        if len(rows) < depth-1 or rows[-1]['S_out'] is None: continue
        m = min(min(r['coinc_margin'] for r in rows), mu)
        if m > best[0]: best = (m, mu, rows)
    return best
print("\nbest achievable two-sided margin (same mu at every AND layer):")
out['best'] = {}
for D in [2, 3, 4, 5, 6]:
    m, mu, rows = best(P0, S1, D)
    print(f"  depth {D}: margin {100*m:.2f}% (mu={mu:.3f}); final spread {rows[-1]['S_out']:.3f}")
    out['best'][D] = dict(margin=m, mu=mu, S_final=rows[-1]['S_out'])
json.dump(out, open('t4.json', 'w'), default=str, indent=1)
