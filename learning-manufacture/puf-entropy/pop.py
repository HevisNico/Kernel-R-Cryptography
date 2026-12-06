import sys, numpy as np, time
from multiprocessing import Pool
from core import *
NDEV=int(sys.argv[4]) if len(sys.argv)>4 else 500
NOR=300; NSEQ=100
def setup(eps, hmode, hn):
    rng = np.random.default_rng(12345)
    chals_or = [rand_chal(rng) for _ in range(NOR)]
    chals_seq = [rand_chal(rng) for _ in range(NSEQ)]
    common_hist = rand_history(np.random.default_rng(777), hn) if hn else None
    return chals_or, chals_seq, common_hist
def one(args):
    d, eps, hmode, hn = args
    chals_or, chals_seq, common_hist = setup(eps, hmode, hn)
    rng = np.random.default_rng(1000 + d)
    params = make_params(eps, rng)
    if hmode == 'none': hist = [[],[],[]]
    elif hmode == 'common': hist = common_hist
    else: hist = rand_history(rng, hn)
    st0 = live(params, hist)
    orc = np.zeros(NOR, int); ort = np.zeros(NOR)
    for c, ch in enumerate(chals_or):
        n, f, _ = query(ch, params, st0); orc[c] = n; ort[c] = f
    seqc = np.zeros(NSEQ, int); seqt = np.zeros(NSEQ); traj = np.zeros((NSEQ+1, 4))
    st = st0; traj[0] = st['z'] + [st['b']]
    for k, ch in enumerate(chals_seq):
        n, f, st = query(ch, params, st); seqc[k] = n; seqt[k] = f; traj[k+1] = st['z'] + [st['b']]
    caps = np.log([p[0] for p in params])
    return orc, ort, seqc, seqt, traj, caps
if __name__ == '__main__':
    eps = float(sys.argv[1]); hmode = sys.argv[2]; hn = int(sys.argv[3])
    t0 = time.time()
    with Pool(4) as P:
        res = P.map(one, [(d, eps, hmode, hn) for d in range(NDEV)], chunksize=8)
    out = {k: np.array([r[i] for r in res]) for i, k in enumerate(['orc','ort','seqc','seqt','traj','caps'])}
    chals_or, chals_seq, _ = setup(eps, hmode, hn)
    out['Xor'] = np.array([feat(c) for c in chals_or]); out['Xseq'] = np.array([feat(c) for c in chals_seq])
    np.savez(f'pop_{eps}_{hmode}_{hn}.npz', **out)
    print(eps, hmode, hn, 'done', round(time.time()-t0,1), 's')
