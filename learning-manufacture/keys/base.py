import os
import sys, math, time, numpy as np
sys.path.insert(0, os.path.join(os.environ.get("KERNEL_R", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "kernel-R")), "archive/reciprocal/experiments/reciprocal"))
from engine import simulate, Device, NOMINAL
Z0 = [math.log(.3), math.log(1.2), math.log(.3)]
def device(eps, rng):
    params = [list(NOMINAL * (1 + eps * rng.standard_normal(5))) for _ in range(3)]
    for p in params: p[0] = min(p[0], 4.0) if eps == 0 else p[0]
    return Device(params=params, initial_q=.1, initial_m=[.025]*3, initial_z=list(Z0), initial_b=2/25, initial_aux=[0,0,0])
def arrivals(rng, n=3, gap=2.5, J=0.5):
    return [list(np.cumsum(gap + rng.uniform(0, J, n)) - gap + 0.5 + 0.37*j) for j in range(3)]
def rho(arr, dev, end):
    out = simulate(arr, dev, end)
    z = np.log(np.array(out['final_gain']))
    return np.mod(z - np.array(Z0), 0.6), out
if __name__ == "__main__":
    rng = np.random.default_rng(0)
    t0 = time.time()
    for k in range(20):
        arr = arrivals(rng); r, out = rho(arr, device(0, rng), 14.0)
    print("sec/sim", (time.time()-t0)/20, "rho", r, "fires", len(out['outputs']), "doses", out['activity']['gain_dose'])
