"""Task 2a: widest box for an in-cell race (netRace/nativeRace lessons {0,2},{1,2}) robust over the box.
Variants:  'formal'   family {{0,2},{1,2}}                      (race only; outcome stored in ports 0/1)
           'readout'  family {{0,2},{1,2},{0},{1}}             (race + in-cell readout of the winner by {0}/{1}:
                       counts of silent presentations before FIRE differ between the two race outcomes)
Design: ports 0,1 at gain a, port 2 at gain c, caps C01, C2.  Random search + bisection on eps."""
import sys, math, numpy as np
from cellcheck import certify_cell, is_race, readout_counts
from law import gstar_range, MU
def feasible(e, a, c, C01, C2, variant):
    fam = [(0, 2), (1, 2)] + ([(0,), (1,)] if variant == 'readout' else [])
    s = certify_cell(e, [a, a, c], [C01, C01, C2], fam)
    if s is None or not is_race(s, (0, 2), (1, 2)): return None
    if variant == 'readout':
        kx = s.step[((0, 0, 0), (0, 2))]; ky = s.step[((0, 0, 0), (1, 2))]
        if readout_counts(s, kx, (0,)) == readout_counts(s, ky, (0,)): return None
    return s
def search(e, variant, N, rng):
    glo, _ = gstar_range(e); Slo = glo/(1+MU)/(1+e)
    for _ in range(N):
        x = rng.uniform(0.02, 0.995); tot = Slo*rng.uniform(0.97, 1.0)
        a, c = tot*(1-x), tot*x
        C01 = a*math.exp(rng.uniform(0.3, 2.0)); C2 = c*math.exp(rng.uniform(0.3, 2.0))
        if rng.uniform() < 0.3: C01, C2 = 50.0, 50.0
        s = feasible(e, a, c, C01, C2, variant)
        if s: return (a, c, C01, C2), s
    return None, None
if __name__ == "__main__":
    variant = sys.argv[1]; rng = np.random.default_rng(1); N = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
    lo, hi = 0.0, 0.0814; best = None
    for _ in range(14):
        mid = (lo+hi)/2; d, s = search(mid, variant, N, rng)
        if d: lo = mid; best = (mid, d, s)
        else: hi = mid
        print(f"  eps={mid:.5f}: {'feasible ' + str(np.round(d, 4)) if d else 'none'}", flush=True)
    e, d, s = best
    print(f"variant {variant}: widest certified eps found = {e:.5f}; design a={d[0]:.4f} c={d[1]:.4f} C01={d[2]:.4f} C2={d[3]:.4f}; "
          f"states {len(s.states)}; margins silent {s.marg['sil']:.2e} fire {s.marg['fire']:.2e}")
