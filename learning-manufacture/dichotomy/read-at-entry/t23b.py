import math, json, itertools, numpy as np
from scipy.optimize import brentq
from cell import *
out = {}
# F: reads each followed by a knock during FAST (fire+0.5) on port 2 -> protected MARK every read
z0 = [math.log(.3), math.log(4), math.log(.3)]
c = Cell(z0); rows = []
for n in range(14):
    t = c.t + 1.0; c.deliver(1, t); nf = len(c.fires)
    while len(c.fires) == nf: c.run_to(c.t + 0.01)
    F = c.fires[-1]; bb = c.b; c.deliver(2, F + 0.5); c.quiesce(extra=0.0)
    ro = [x for x, k, d in c.log if k == "REOPEN"][-1]
    rows.append(dict(read=n + 1, lat=round(F - t, 9), b=round(c.b, 9), db_doses=round((c.b - bb) / .1, 6),
                     z=[round(v, 6) for v in c.z], slow=round(ro - F - 1, 6), bcap=bool(c.bcap)))
    print(rows[-1])
out["F_read_plus_FAST_knock"] = rows
# T3: sealed present
rows = []
for b in [0.0, 1e-3, 0.01, 0.08, 1.1]:
    c = Cell([math.log(.3), math.log(4), math.log(.3)], b=b); c.deliver(1, 1.0)
    ok = c.quiesce(tmax=1500.0)
    ro = [x for x, k, d in c.log if k == "REOPEN"]
    rows.append(dict(b=b, fire=round(c.fires[0], 6), reopen=(round(ro[0], 6) if ro else None), slow=(round(ro[0] - c.fires[0] - 1, 6) if ro else None),
                     predicted=(math.log(2.5) / b if b > 0 else None), q_end=round(c.y[0], 6), mode=MODEN[c.P], t_end=round(c.t, 3)))
    print(rows[-1])
out["T3_reopen_vs_b"] = rows
# T3b: try to hold the present open by knocking during SLOW: knocks every 2 units while SLOW
c = Cell([math.log(.3), math.log(4), math.log(.3)]); c.deliver(1, 1.0); k = 0
tt = 3.0
while c.P != READY or k == 0:
    c.deliver(2 if k % 2 == 0 else 0, tt); k += 1; tt += 2.0
    if tt > 200: break
c.quiesce()
ro = [x for x, kk, d in c.log if kk == "REOPEN"][0]
out["T3_knock_holding"] = dict(knocks=k, reopen=ro, b=c.b, unknocked_reopen=1.0 + 0.19479 + 1 + math.log(2.5) / 0.08)
print(out["T3_knock_holding"])
# T1 continuous-z resolution: latency L(G) from r + G h(L) = 1
def L(G): return brentq(lambda u: R + G * h(u) - 1, 1e-9, 1.0)
Gth = (1 - R) / h(1.0)
Gs = np.linspace(Gth * 1.0000001, 4.0, 200001)
Ls = np.array([L(g) for g in Gs[::50]])
res = {}
for d in (1e-2, 1e-3, 1e-4, 1e-6):
    nb = len(set(np.floor(Ls / d).astype(int)))
    res[d] = dict(levels=nb, bits_upper=math.log2(nb))
out["T1_continuous_single_port"] = dict(Gth=Gth, L_at_Gth=L(Gth * 1.0000001), L_at_4=L(4.0), resolution=res)
print(out["T1_continuous_single_port"])
# exact-reveal probe counts on the T1 dose grid (adaptive, nondestructive when possible)
def zof(k): return min(Z_CAP, math.log(0.3) + 0.6 * k)
counts = []; writes = []
for ks in itertools.product(range(6), repeat=3):
    g = [math.exp(zof(k)) for k in ks]; kk = list(ks); n = 0; w = 0
    strong = [i for i in range(3) if g[i] >= Gth]
    if strong:
        j = strong[0]
        # probe ports in order until a fire; failures write a dose
        n = 0
        for i in range(3):
            n += 1
            if g[i] >= Gth: break
            n -= 1  # we will instead not probe weak ports alone if we already know a strong port; adaptively we don't know: count failures
            n += 1; w += 1  # failure (no fire) writes a dose on port i
            kk[i] += 1; g[i] = math.exp(zof(kk[i]))
            if g[i] >= Gth: n += 1; break
        n += 2  # the two remaining ports paired with the known strong port -> fire, latency gives each exactly
    else:
        # staircase on port 0 until fire, then pair the others
        while g[0] < Gth:
            n += 1; w += 1; kk[0] += 1; g[0] = math.exp(zof(kk[0]))
        n += 1 + 2
    counts.append(n); writes.append(w)
out["T1_reveal"] = dict(mean_probes=float(np.mean(counts)), max_probes=int(max(counts)), min_probes=int(min(counts)),
                       mean_doses_written=float(np.mean(writes)), frac_zero_write=float(np.mean(np.array(writes) == 0)))
print(out["T1_reveal"])
json.dump(out, open("t23b.json", "w"), indent=1, default=float)
