"""T2: fire margin |G - G*| over the reachable grid; exact box extremes via monotonicity (+ sampled check)."""
import math, itertools, json, numpy as np
from pcell import nominal, hfun, keys, perturb
from ana import Gstar, dose
from t1_ana import grid_levels, SUBSETS, sample
P0 = nominal()

def term_range(eps, i, k):
    g0 = P0['g0'][i]; C = P0['C'][i]
    dmax = P0['kz']*(1+eps)*(P0['m_error'][i]*(1+eps) - P0['m_ready'][i]*(1-eps))
    dmin = P0['kz']*(1-eps)*(P0['m_error'][i]*(1-eps) - P0['m_ready'][i]*(1+eps))
    hi = min(g0*(1+eps)*math.exp(k*dmax), C*(1+eps)); lo = min(g0*(1-eps)*math.exp(k*dmin), C*(1-eps))
    return lo, hi
def gstar_range(eps):
    vals = []
    for sa, sk, sq, sr in itertools.product([-1, 1], repeat=4):
        a = P0['a']*(1+sa*eps); k = P0['kappa']*(1+sk*eps)
        vals.append((P0['q_fire']*(1+sq*eps) - P0['r']*(1+sr*eps))/hfun(1, a, k))
    return min(vals), max(vals)
# monotonicity sanity of h(1) in a,kappa
a0, k0 = P0['a'], P0['kappa']
print("dh/da>0:", hfun(1, a0*1.01, k0) > hfun(1, a0, k0), " dh/dk<0:", hfun(1, a0, k0*1.01) < hfun(1, a0, k0))

# nominal grid: max k per port
K = [len(grid_levels(P0, i)) - 1 for i in range(3)]
Gs0 = Gstar(P0); print("G* nominal", Gs0, "K", K)
rows = []
for S in SUBSETS:
    for ks in itertools.product(*[range(K[i]+1) for i in S]):
        Gn = sum(min(P0['g0'][i]*math.exp(k*dose(P0, i)), P0['C'][i]) for i, k in zip(S, ks))
        rows.append(dict(S=S, k=ks, G=Gn, rel=(Gn-Gs0)/Gs0))
rows.sort(key=lambda r: abs(r['rel']))
print("nominal: closest grid G to G*:")
for r in rows[:10]: print("  ", r['S'], r['k'], round(r['G'], 5), f"{100*r['rel']:+.3f}%")
out = dict(nominal_Gstar=Gs0, closest=rows[:12])
for eps in [0.003, 0.01, 0.03, 0.1]:
    glo, ghi = gstar_range(eps); amb = []; worst = (1e9, None)
    for r in rows:
        lo = sum(term_range(eps, i, k)[0] for i, k in zip(r['S'], r['k']))
        hi = sum(term_range(eps, i, k)[1] for i, k in zip(r['S'], r['k']))
        if lo >= ghi: m = (lo - ghi)/Gs0
        elif hi < glo: m = (glo - hi)/Gs0
        else: m = -1; amb.append((r['S'], r['k'], round(lo, 4), round(hi, 4)))
        if m < worst[0]: worst = (m, (r['S'], r['k'], round(r['G'], 5)))
    print(f"box ±{eps*100}%: G* in [{glo:.5f},{ghi:.5f}]  uniform margin mu = {worst[0]*100:.3f}% at {worst[1]}; ambiguous (S,k): {len(amb)}")
    for x in amb[:12]: print("    ambiguous", x)
    # cap-contact ambiguity: grid points where 'capped or not' depends on box
    capamb = []
    for i in range(3):
        for k in range(1, 8):
            g0 = P0['g0'][i]; C = P0['C'][i]
            dmax = P0['kz']*(1+eps)*(P0['m_error'][i]*(1+eps) - P0['m_ready'][i]*(1-eps))
            dmin = P0['kz']*(1-eps)*(P0['m_error'][i]*(1-eps) - P0['m_ready'][i]*(1+eps))
            ghi_ = g0*(1+eps)*math.exp(k*dmax); glo_ = g0*(1-eps)*math.exp(k*dmin)
            if glo_ < C*(1+eps) and ghi_ > C*(1-eps): capamb.append((i, k, round(glo_, 4), round(ghi_, 4)))
    print("    cap-contact ambiguous (port,k,[g range]):", capamb)
    out[str(eps)] = dict(Gstar_range=[glo, ghi], mu=worst[0], mu_at=worst[1], ambiguous=amb, cap_ambiguous=capamb)
# sampled check of the exact bound at 0.3%
for eps in [0.003, 0.1]:
    mus = []
    for e in sample(eps, 2000, 7):
        P = perturb(P0, e); G_ = Gstar(P); m = 1e9
        for r in rows:
            Gp = sum(min(P['g0'][i]*math.exp(k*dose(P, i)), P['C'][i]) for i, k in zip(r['S'], r['k']))
            if (Gp >= G_) != (r['G'] >= Gs0): m = -abs(Gp-G_)/G_ if m > 0 else min(m, -abs(Gp-G_)/G_); continue
            if m > 0: m = min(m, abs(Gp-G_)/G_)
        mus.append(m)
    print(f"sampled ±{eps*100}% (2000 pts): min margin {min(mus)*100:.3f}%, fraction of points with a sign flip vs nominal {np.mean(np.array(mus)<0):.3f}")
    out['sampled_'+str(eps)] = dict(min=min(mus), flipfrac=float(np.mean(np.array(mus) < 0)))
json.dump(out, open('t2.json', 'w'), default=str, indent=1)
