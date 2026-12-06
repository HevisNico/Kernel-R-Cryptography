"""Attack 2: low-degree / local-feature learning of membership t in P for triples t inside W.
Train logistic regression and gradient boosting on local features pooled from training instances; report mean per-instance
test AUC vs (n, c). Also single-feature AUCs, BP marginal reference, and exact cover-count frequency at small n."""
import sys, os, json, time
import numpy as np
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import Inst, auc

FEATS = ['degW_min', 'degW_mid', 'degW_max', 'degW_sum', 'degL_min', 'degL_max', 'degL_sum',
         'out_sum', 'out_max', 'out1_sum', 'out1_max', 'out2_sum',
         'nconf', 'nconf2', 'conf_degsum_mean', 'conf_degsum_min', 'n2_disjoint',
         'loc_logsurv', 'loc_minrem', 'fl1_forced', 'fl1_conflict', 'fl0_forced', 'fl0_conflict',
         'hop2_mean_degW']


def up_local(I, fix1, fix0, cap=10**9):
    """event-driven unit propagation from a partial assignment; returns (n_forced_triples, conflict)"""
    inc = I.inc; les = I.les
    dead = set(); chosen = set(); covered = set()
    cnt = {}
    def cntp(p):
        if p not in cnt: cnt[p] = len(inc[p])
        return cnt[p]
    queue = []
    def kill(j):
        if j in dead or j in chosen: return
        dead.add(j)
        for p in les[j]:
            cntp(p); cnt[p] -= 1
            if p not in covered: queue.append(p)
    def choose(j):
        if j in dead: return False
        if j in chosen: return True
        for p in les[j]:
            if p in covered: return False
        chosen.add(j)
        for p in les[j]: covered.add(p)
        for p in les[j]:
            for i in inc[p]:
                if i != j: kill(i)
        return True
    ok = True
    for j in fix0: kill(j)
    for j in fix1:
        if not choose(j): ok = False
    while ok and queue:
        p = queue.pop()
        if p in covered: continue
        c = cntp(p)
        if c == 0: ok = False; break
        if c == 1:
            js = [i for i in inc[p] if i not in dead]
            if len(js) != 1 or not choose(js[0]): ok = False; break
        if len(chosen) > cap: break
    return len(chosen) - len(fix1), (not ok)


def features(I):
    W = set(I.W); idx = I.idx; w = I.w; m = I.m; les = I.les; inc = I.inc
    degW = np.array([len(x) for x in inc])
    degL = np.zeros(w); out = np.zeros(w); out1 = np.zeros(w); out2 = np.zeros(w)
    for T in I.L:
        inW = [e for e in T if e in W]
        for e in inW:
            degL[idx[e]] += 1
            if len(inW) < 3: out[idx[e]] += 1
            if len(inW) == 1: out1[idx[e]] += 1
            if len(inW) == 2: out2[idx[e]] += 1
    dsum = degW[les].sum(1)
    X = np.zeros((m, len(FEATS)))
    for j in range(m):
        T = les[j]; dW = np.sort(degW[T]); dL = degL[T]
        conf = set()
        for p in T: conf.update(inc[p])
        conf.discard(j); conf = list(conf)
        nconf2 = sum(1 for i in conf if len(set(les[i]) & set(T)) >= 2)
        cds = dsum[conf] if conf else np.array([0.])
        # boundary ports: ports of conflicting triples outside T
        rem = {}
        for i in conf:
            for p in les[i]:
                if p not in T: rem[p] = rem.get(p, 0) + 1
        surv = [(degW[p] - r) for p, r in rem.items()]
        logsurv = sum(np.log(max(degW[p] - r, 0.5) / degW[p]) for p, r in rem.items())
        minrem = min(surv) if surv else 9
        # distance-2 triples disjoint from T
        n2 = set()
        for p in rem:
            for i in inc[p]:
                if not (set(les[i]) & set(T)): n2.add(i)
        hop2 = degW[list(rem)].mean() if rem else 0
        f1, c1 = up_local(I, [j], [])
        f0, c0 = up_local(I, [], [j])
        X[j] = [dW[0], dW[1], dW[2], dW.sum(), dL.min(), dL.max(), dL.sum(),
                out[T].sum(), out[T].max(), out1[T].sum(), out1[T].max(), out2[T].sum(),
                len(conf), nconf2, cds.mean(), cds.min(), len(n2),
                logsurv, minrem, f1, c1, f0, c0, hop2]
    return X


def cover_freq(I, cap=5000, node_cap=300000):
    """fraction of (enumerated, capped) exact covers containing each triple"""
    m = I.m; w = I.w; les = I.les; inc = I.inc
    covered = [False] * w; blocked = [0] * m; cnt = [0]; nodes = [0]; freq = np.zeros(m); stack = []
    def rec():
        nodes[0] += 1
        if cnt[0] >= cap or nodes[0] >= node_cap: return
        best = None; bl = None
        for p in range(w):
            if not covered[p]:
                l = [j for j in inc[p] if blocked[j] == 0]
                if not l: return
                if best is None or len(l) < len(bl):
                    best = p; bl = l
                    if len(l) == 1: break
        if best is None:
            cnt[0] += 1
            for j in stack: freq[j] += 1
            return
        for j in bl:
            for p in les[j]:
                covered[p] = True
                for i in inc[p]: blocked[i] += 1
            stack.append(j); rec(); stack.pop()
            for p in les[j]:
                covered[p] = False
                for i in inc[p]: blocked[i] -= 1
    rec()
    return freq / max(cnt[0], 1), cnt[0], (cnt[0] >= cap or nodes[0] >= node_cap)


def make(args):
    n, c, seed, want_cf = args
    I = Inst(n, c, seed)
    X = features(I)
    from sp import Solver
    S = Solver(I); S.reset(); _, lm = S.bp(iters=500)
    lm = np.where(np.isfinite(lm), lm, -50)
    cf = None; ncov = None
    if want_cf:
        cf, ncov, capped = cover_freq(I)
    return dict(n=n, c=c, seed=seed, X=X, y=I.isP.astype(int), bp=lm, cf=cf, ncov=ncov)


if __name__ == "__main__":
    from sklearn.linear_model import LogisticRegression
    from sklearn.ensemble import HistGradientBoostingClassifier
    from sklearn.preprocessing import StandardScaler
    from sklearn.pipeline import make_pipeline
    ns = [int(x) for x in sys.argv[1].split(',')]; cs = [float(x) for x in sys.argv[2].split(',')]
    outf = sys.argv[3]; target = int(sys.argv[4]) if len(sys.argv) > 4 else 24000
    pool = Pool(int(sys.argv[5]) if len(sys.argv) > 5 else 4)
    for c in cs:
        for n in ns:
            t0 = time.time()
            m_est = max(1, int(0.75 * n * (1.6 if c >= 4 else 1.4)))
            ntr = max(4, min(300, target // m_est)); nte = max(6, min(150, (target // 2) // m_est))
            jobs = [(n, c, 900000 + 7919 * i + n + int(100 * c), n <= 90 and i >= ntr) for i in range(ntr + nte)]
            data = pool.map(make, jobs)
            tr, te = data[:ntr], data[ntr:]
            Xtr = np.vstack([d['X'] for d in tr]); ytr = np.concatenate([d['y'] for d in tr])
            lr = make_pipeline(StandardScaler(), LogisticRegression(max_iter=2000, C=1.0)).fit(Xtr, ytr)
            gb = HistGradientBoostingClassifier(max_iter=200, max_depth=4, learning_rate=0.08).fit(Xtr, ytr)
            res = dict(n=n, c=c, ntrain=ntr, ntest=nte, mtrain=int(len(ytr)), w_mean=None)
            a_lr = [auc(lr.decision_function(d['X']), d['y']) for d in te]
            a_gb = [auc(gb.predict_proba(d['X'])[:, 1], d['y']) for d in te]
            a_bp = [auc(d['bp'], d['y']) for d in te]
            # GB with BP marginal appended (stacking reference)
            Xtr2 = np.hstack([Xtr, np.concatenate([d['bp'] for d in tr])[:, None]])
            gb2 = HistGradientBoostingClassifier(max_iter=200, max_depth=4, learning_rate=0.08).fit(Xtr2, ytr)
            a_gb2 = [auc(gb2.predict_proba(np.hstack([d['X'], d['bp'][:, None]]))[:, 1], d['y']) for d in te]
            single = {}
            for fi, name in enumerate(FEATS):
                a = np.array([auc(d['X'][:, fi], d['y']) for d in te])
                single[name] = float(np.nanmean(np.maximum(a, 1 - a)) if np.nanmean(a) >= 0.5 else np.nanmean(1 - a))
            res.update(auc_lr=float(np.nanmean(a_lr)), auc_lr_sd=float(np.nanstd(a_lr)), auc_gb=float(np.nanmean(a_gb)),
                       auc_gb_sd=float(np.nanstd(a_gb)), auc_bp=float(np.nanmean(a_bp)), auc_gb_bp=float(np.nanmean(a_gb2)),
                       single={k: round(v, 3) for k, v in sorted(single.items(), key=lambda kv: -kv[1])[:6]},
                       time=round(time.time() - t0, 1))
            cfd = [d for d in te if d['cf'] is not None]
            if cfd:
                res['auc_coverfreq'] = float(np.nanmean([auc(d['cf'], d['y']) for d in cfd]))
                res['ncov_median'] = float(np.median([d['ncov'] for d in cfd]))
            # top-|P| precision for GB: fraction of P recovered by taking top w/3 triples
            prec = []
            for d in te:
                s = gb.predict_proba(d['X'])[:, 1]; kP = int(d['y'].sum()); top = np.argsort(-s)[:kP]
                prec.append(d['y'][top].mean())
            res['gb_top_prec'] = float(np.mean(prec)); res['base_rate'] = float(np.mean([d['y'].mean() for d in te]))
            print(json.dumps(res), flush=True)
            with open(outf, 'a') as f: f.write(json.dumps(res) + '\n')
