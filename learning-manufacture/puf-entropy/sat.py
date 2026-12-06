# Saturated devices: after 100 sequential random queries every device sits at caps (z_i=ln C_i, b=1.1).
# Measure oracle count responses (and stability: saturated device no longer writes -> repeatable).
import sys, numpy as np, time
from multiprocessing import Pool
from core import *
NDEV=400; NOR=300
def chals():
    rng = np.random.default_rng(999)
    A = [rand_chal(rng) for _ in range(NOR)]
    Bc = []   # "dense" challenges: up to 2 pulses per port in [0,6], separation >1.6
    for _ in range(NOR):
        ch = []
        for j in range(3):
            t1 = rng.uniform(0, 4); ch.append([float(t1)] + ([float(t1 + 1.6 + rng.uniform(0, 2))] if rng.random() < .5 else []))
        Bc.append(ch)
    return A, Bc
def one(args):
    d, eps = args
    rng = np.random.default_rng(1000 + d); params = make_params(eps, rng)
    st = birth_state(); r2 = np.random.default_rng(5)
    for _ in range(100): _, _, st = query(rand_chal(r2), params, st)
    A, Bc = chals(); out = []
    for ch in A + Bc:
        n, f, new = query(ch, params, st); out.append((n, f, float(np.abs(np.r_[new['z'], new['b']] - np.r_[st['z'], st['b']]).max())))
    # repeatability: query the SAME physical device sequentially with the dense set, compare to oracle
    seq = []; s2 = st
    for ch in Bc: n, f, s2 = query(ch, params, s2); seq.append(n)
    return np.array(out), np.array(seq), np.r_[st['z'], st['b']], np.log([p[0] for p in params])
if __name__ == '__main__':
    eps = float(sys.argv[1]); t0 = time.time()
    with Pool(4) as P: res = P.map(one, [(d, eps) for d in range(NDEV)], chunksize=8)
    A, Bc = chals()
    np.savez(f'sat_{eps}.npz', out=np.array([r[0] for r in res]), seq=np.array([r[1] for r in res]),
             st=np.array([r[2] for r in res]), caps=np.array([r[3] for r in res]),
             XA=np.array([feat(c) for c in A]))
    print('sat', eps, round(time.time()-t0, 1))
