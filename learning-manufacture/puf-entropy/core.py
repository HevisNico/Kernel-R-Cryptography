import os
import sys, math, numpy as np
sys.path.insert(0, os.path.join(os.environ.get("KERNEL_R", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "kernel-R")), "archive/reciprocal/experiments/reciprocal"))
from engine import simulate, Device, NOMINAL
Z0 = [math.log(.3), math.log(1.2), math.log(.3)]
B0 = 2/25
W = 3.0        # challenge window: arrivals in [0,W]
def make_params(eps, rng):
    return [list(NOMINAL * (1 + eps * rng.standard_normal(5))) for _ in range(3)]
def birth_state():
    return dict(q=.1, m=[.025]*3, z=list(Z0), b=B0)
def run(arr, params, st, end):
    dev = Device(params=params, initial_q=st['q'], initial_m=list(st['m']), initial_z=list(st['z']),
                 initial_b=st['b'], initial_aux=[0,0,0])
    return simulate(arr, dev, end)
def query(chal, params, st):
    """chal: list of 3 lists of arrival times (relative). Returns (count, first_fire_time, new_state)."""
    last = max([t for p in chal for t in p], default=0.)
    end = last + 16.0
    for _ in range(6):
        out = run(chal, params, st, end)
        fs = out['final_state']
        if fs['main_mode'] == 0 and all(a == 0 for a in fs['aux_modes']):
            break
        end += 10.
    else:
        raise RuntimeError('did not relax')
    new = dict(q=fs['q'], m=list(fs['aux_charge']), z=list(np.log(out['final_gain'])), b=out['final_b'])
    o = out['outputs']
    return len(o), (o[0] if o else -1.), new
def rand_chal(rng, pres=0.85):
    ch = []
    for j in range(3):
        ch.append([float(rng.uniform(0, W))] if rng.random() < pres else [])
    if not any(ch):
        j = rng.integers(3); ch[j] = [float(rng.uniform(0, W))]
    return ch
def rand_history(rng, n, span_per=4.0):
    """random training train: n pulses spread on 3 ports, per-port separation > 2.0"""
    T = n * span_per / 3 * 1.0
    arr = []
    for j in range(3):
        k = int(rng.binomial(n, 1/3))
        ts = np.sort(rng.uniform(0, T, k))
        # enforce separation 2.0
        out = []
        for t in ts:
            if not out or t - out[-1] > 2.0: out.append(float(t))
        arr.append([t + 0.5 for t in out])
    return arr
def live(params, hist, st=None):
    st = st or birth_state()
    if not any(hist): return st
    _, _, new = query(hist, params, st)
    return new
def feat(ch):
    x = []
    for j in range(3):
        x += [1. if ch[j] else 0., ch[j][0] if ch[j] else 0.]
    return x
