"""B2: hiding of the lived packing P given public (curriculum, W).
For each instance: enumerate exact covers of W (DLX), weight each by Pr_order[greedy outputs it] (exact DP or
sequential importance sampling), report entropies, backbone, marginals, parity bias.
Usage: python3 run_b2.py n c reps out.jsonl [enum_cap enum_tlim]"""
import sys, json, math, time, random
import numpy as np
from b2lib import *

import os
NSUB = int(os.environ.get('NSUB', 10000))       # covers weighted per instance (uniform subsample if Z larger)
S1, GAM = 300, 2.0  # stage-1 IS samples, proposal exponent
TOP, S2 = 30, 20000 # stage-2: re-estimate top covers precisely
EXACT_M = 17        # exact DP for all weighted covers when |P| <= EXACT_M
NHASH = 32

def run(n, c, i, cap, tlim):
    seed = 1000003 * n + 7919 * int(round(10 * c)) + i
    rng, L, masks, order = make(n, c, seed)
    W, P = greedy(masks, order); m = len(P); Wn = bin(W).count('1')
    t0 = time.time()
    covers, complete, inside = enumerate_covers(W, L, masks, n, cap, tlim)
    tenum = time.time() - t0
    Pl = tuple(sorted(P))
    if Pl not in set(covers): covers.append(Pl)   # lived P is always a cover; keep it if enumeration was cut
    Z = len(covers)
    # --- backbone over all enumerated covers
    cov_arr = np.array(covers, dtype=np.int32)                       # Z x m
    lid = {j: k for k, j in enumerate(inside)}
    lidarr = np.full(len(L), -1, np.int64); lidarr[inside] = np.arange(len(inside))
    cnt_all = np.bincount(lidarr[cov_arr].ravel(), minlength=len(inside))
    backbone = sum(cnt_all[lid[j]] == Z for j in Pl) / m
    umarg_P = np.array([cnt_all[lid[j]] / Z for j in Pl])
    # --- weighting subsample
    r = random.Random(seed + 17)
    if Z > NSUB:
        sub_idx = sorted(r.sample(range(Z), NSUB))
        if covers.index(Pl) not in sub_idx: sub_idx[0] = covers.index(Pl)
    else:
        sub_idx = list(range(Z))
    sub = [covers[k] for k in sub_idx]
    t0 = time.time()
    if m <= EXACT_M:
        lw, _, _ = weights(L, n, sub, 0); method = 'exact'
        lw2 = lw.copy()
    else:
        lw, se, ess = weights(L, n, sub, 1, S1, GAM, seed % 100000); method = 'IS'
        lw2 = lw.copy()
        top = np.argsort(-lw)[:TOP]
        if m <= 21:
            ref, _, _ = weights(L, n, [sub[k] for k in top], 0); method = 'IS+exact-top'
        else:
            ref, _, _ = weights(L, n, [sub[k] for k in top], 1, S2, GAM, seed % 100000 + 1)
        lw2[top] = ref
    tw = time.time() - t0
    scale = Z / len(sub)
    mx = lw2.max()
    w = np.exp(lw2 - mx)   # stage-2 refined values for the top covers, stage-1 for the rest
    Ssum = w.sum() * scale
    p = w / w.sum()                                  # normalised over the subsample (each stands for `scale` covers)
    Hinf = math.log2(Ssum / w.max())                 # max taken over the subsample (stage-2 refined)
    H = math.log2(Ssum) - float((p * np.log2(w)).sum())  # = -sum p log p over the full set, estimated
    lived_k = sub.index(Pl)
    lived_surprise = math.log2(Ssum / w[lived_k])
    spread = float(lw2.max() - lw2.min())
    # --- greedy marginals of P's lessons and of all lessons in W
    sub_arr = np.array(sub, dtype=np.int32)
    gm = np.zeros(len(inside)); np.add.at(gm, lidarr[sub_arr].ravel(), np.repeat(p, m))
    gmarg_P = np.array([gm[lid[j]] for j in Pl])
    used = gm > 0
    # --- parity bias: public random bit per curriculum lesson, h(P') = XOR over P'
    hr = np.random.default_rng(seed + 31337)
    bits = hr.integers(0, 2, size=(NHASH, len(L))).astype(np.int8)
    gbias = np.array([abs(float(np.bitwise_xor.reduce(b[sub_arr], axis=1) @ p) - 0.5) for b in bits])
    ubias = np.array([abs(float(np.bitwise_xor.reduce(b[cov_arr], axis=1).mean()) - 0.5) for b in bits])
    return dict(n=n, c=c, i=i, seed=seed, k=len(L), m=m, W=Wn, Z=Z, complete=complete, tenum=round(tenum, 2),
                nsub=len(sub), method=method, tw=round(tw, 2),
                Hinf=Hinf, H=H, logZ=math.log2(Z), spread_nats=spread, lived_surprise=lived_surprise,
                backbone=backbone,
                gmarg_P_gt09=float((gmarg_P > 0.9).mean()), gmarg_P_lt01=float((gmarg_P < 0.1).mean()),
                umarg_P_gt09=float((umarg_P > 0.9).mean()),
                gmarg_P_mean=float(gmarg_P.mean()), umarg_P_mean=float(umarg_P.mean()),
                n_lessons_used=int(used.sum()), gmarg_all_gt09=int((gm > 0.9).sum()),
                gmarg_all_lt01_used=int(((gm < 0.1) & used).sum()),
                gbias0=float(gbias[0]), gbias_mean=float(gbias.mean()), gbias_max=float(gbias.max()),
                ubias0=float(ubias[0]), ubias_mean=float(ubias.mean()), ubias_max=float(ubias.max()))

if __name__ == '__main__':
    n = int(sys.argv[1]); c = float(sys.argv[2]); reps = int(sys.argv[3]); out = sys.argv[4]
    cap = int(sys.argv[5]) if len(sys.argv) > 5 else 1000000
    tlim = float(sys.argv[6]) if len(sys.argv) > 6 else 120
    start = int(sys.argv[7]) if len(sys.argv) > 7 else 0
    with open(out, 'a') as f:
        for i in range(start, reps):
            d = run(n, c, i, cap, tlim)
            f.write(json.dumps(d) + "\n"); f.flush()
            print(n, c, i, d['Z'], d['complete'], f"Hinf={d['Hinf']:.2f} H={d['H']:.2f} logZ={d['logZ']:.2f} bb={d['backbone']:.2f} te={d['tenum']} tw={d['tw']}", flush=True)
