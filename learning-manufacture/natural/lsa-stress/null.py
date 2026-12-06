"""Attack 3: planted-vs-null distinguisher. Real key: (L, W) from greedy random-order maximal packing.
Nulls (each paired with a real instance, same n, k, |W|):
  N1: W' random |W|-subset, random perfect partition P' of W', other triples uniform.
  N2: as N1 but non-P' triples uniform conditioned on meeting W' (curriculum stays 'maximal' w.r.t. W').
  N3: as N2 and additionally the number of non-P' triples inside W' equals the real instance's (|H_W| matched).
Statistics are low-degree counts; we report z-scores (real - null)/sd and a logistic-regression distinguisher (CV AUC)."""
import sys, os, random, json
import numpy as np
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import instance

STATS = ['disjoint_frac', 'inside_per_port', 'ex1_per_port', 'ex2_per_port', 'degL_W_minus_out', 'degHW_var',
         'degHW_frac1', 'pair2_per_port', 'degL_W_var', 'out_deg0_frac', 'corr_degL_degHW']


def stats(n, L, W):
    Wset = set(W); w = len(W); k = len(L)
    degL = np.zeros(n); degH = np.zeros(n); cnt = [0, 0, 0, 0]
    inside = []
    for T in L:
        a = sum(1 for e in T if e in Wset); cnt[a] += 1
        for e in T: degL[e] += 1
        if a == 3:
            inside.append(T)
            for e in T: degH[e] += 1
    inW = np.zeros(n, bool); inW[list(W)] = True
    pairs = {}
    for T in inside:
        for pr in ((T[0], T[1]), (T[0], T[2]), (T[1], T[2])): pairs[pr] = pairs.get(pr, 0) + 1
    pair2 = sum(v * (v - 1) / 2 for v in pairs.values())
    dH = degH[inW]; dLW = degL[inW]
    cor = float(np.corrcoef(dLW, dH)[0, 1]) if dH.std() > 0 and dLW.std() > 0 else 0.
    return [cnt[0] / k, cnt[3] / w, cnt[1] / w, cnt[2] / w, dLW.mean() - degL[~inW].mean() if (~inW).any() else 0.,
            dH.var(), float(np.mean(dH == 1)), pair2 / w, dLW.var(), float(np.mean(degL[~inW] == 0)) if (~inW).any() else 0., cor]


def null_inst(n, k, w, rng, mode, n_inside=None):
    ports = list(range(n)); Wl = rng.sample(ports, w); Wset = set(Wl)
    rng.shuffle(Wl); P = [tuple(sorted(Wl[i:i + 3])) for i in range(0, w, 3)]
    L = set(P)
    if mode == 'N3':
        target_in = len(P) + n_inside
        while len(L) < target_in:
            L.add(tuple(sorted(rng.sample(Wl, 3))))
        while len(L) < k:
            T = tuple(sorted(rng.sample(ports, 3))); a = sum(e in Wset for e in T)
            if 1 <= a <= 2: L.add(T)
    else:
        while len(L) < k:
            T = tuple(sorted(rng.sample(ports, 3)))
            if mode == 'N2' and not any(e in Wset for e in T): continue
            L.add(T)
    return list(L), sorted(Wset)


def pair(args):
    n, c, seed = args
    rng = random.Random(seed); k = int(round(c * n))
    W, inside, P, L = instance(n, k, rng)
    k = len(L)
    sr = stats(n, L, W); out = dict(real=sr)
    for mode in ['N1', 'N2', 'N3']:
        Ln, Wn = null_inst(n, k, len(W), rng, mode, n_inside=len(inside) - len(P))
        out[mode] = stats(n, Ln, Wn)
    return out


if __name__ == "__main__":
    from sklearn.linear_model import LogisticRegression
    from sklearn.preprocessing import StandardScaler
    from sklearn.pipeline import make_pipeline
    from sklearn.model_selection import cross_val_score
    ns = [int(x) for x in sys.argv[1].split(',')]; cs = [float(x) for x in sys.argv[2].split(',')]
    reps = int(sys.argv[3]); outf = sys.argv[4]
    with Pool(4) as pool:
        for c in cs:
            for n in ns:
                data = pool.map(pair, [(n, c, 5000000 + 13 * i + n + int(100 * c)) for i in range(reps)])
                R = np.array([d['real'] for d in data])
                res = dict(n=n, c=c, reps=reps)
                for mode in ['N1', 'N2', 'N3']:
                    N = np.array([d[mode] for d in data])
                    sd = np.sqrt((R.var(0) + N.var(0)) / 2) + 1e-12
                    z = (R.mean(0) - N.mean(0)) / sd   # per-instance effect size (Cohen d)
                    X = np.vstack([R, N]); y = np.r_[np.ones(len(R)), np.zeros(len(N))]
                    cols = [i for i in range(len(STATS)) if X[:, i].std() > 0]
                    a = cross_val_score(make_pipeline(StandardScaler(), LogisticRegression(max_iter=3000)), X[:, cols], y, cv=5, scoring='roc_auc').mean()
                    # best single stat
                    res[mode] = dict(cv_auc=round(float(a), 3), d={s: round(float(v), 2) for s, v in zip(STATS, z)},
                                     real_mean={s: round(float(v), 4) for s, v in zip(STATS, R.mean(0))},
                                     null_mean={s: round(float(v), 4) for s, v in zip(STATS, N.mean(0))})
                print(n, c, {m: res[m]['cv_auc'] for m in ['N1', 'N2', 'N3']},
                      'N3 top d:', sorted(res['N3']['d'].items(), key=lambda kv: -abs(kv[1]))[:3], flush=True)
                with open(outf, 'a') as f: f.write(json.dumps(res) + '\n')
