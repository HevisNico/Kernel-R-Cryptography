"""Check requested by coordinator: AUC of simple counts (port degrees, lessons partly inside W, lessons-per-port inside W)
for decoy-vs-P among triples inside W; includes c ~ 6.3 where (k-|P|)/n ~ 6. Also protocol stats (decoy densities)."""
import sys, os, json
import numpy as np
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import Inst, auc
from feats import make, FEATS

SIMPLE = ['degW_min', 'degW_mid', 'degW_max', 'degW_sum', 'degL_min', 'degL_max', 'degL_sum',
          'out_sum', 'out_max', 'out1_sum', 'out1_max', 'out2_sum']

def proto(args):
    n, c, seed = args
    I = Inst(n, c, seed); Wset = set(I.W); P = len(I.P)
    a = [sum(e in Wset for e in T) for T in I.L]
    return dict(k=len(I.L), w=I.w, P=P, inside=I.m, t1=a.count(1), t2=a.count(2), t3=a.count(3) - P, t0=a.count(0))

if __name__ == "__main__":
    from sklearn.linear_model import LogisticRegression
    from sklearn.preprocessing import StandardScaler
    from sklearn.pipeline import make_pipeline
    cols = [FEATS.index(s) for s in SIMPLE]
    outf = sys.argv[1]
    with Pool(2) as pool:
        for c in [3, 4, 4.5, 5, 6.3]:
            for n in [120, 240, 480]:
                pr = pool.map(proto, [(n, c, 700000 + i) for i in range(20)])
                f = lambda k: float(np.mean([p[k] for p in pr]))
                res = dict(n=n, c=c, k_over_n=f('k') / n, W_over_n=f('w') / n, P_over_n=f('P') / n,
                           decoys_per_port=(f('k') - f('P')) / n, decoys_inside_W_per_Wport=f('t3') / f('w'),
                           decoys_inside_per_port_n=f('t3') / n, frac_decoys_1W=f('t1') / (f('k') - f('P')),
                           frac_decoys_2W=f('t2') / (f('k') - f('P')), frac_decoys_3W=f('t3') / (f('k') - f('P')), any_0W=f('t0'))
                m_est = int(0.8 * n * 1.8); ntr = max(6, 30000 // m_est); nte = max(6, 12000 // m_est)
                data = pool.map(make, [(n, c, 800000 + 7919 * i + n, False) for i in range(ntr + nte)])
                tr, te = data[:ntr], data[ntr:]
                X = np.vstack([d['X'][:, cols] for d in tr]); y = np.concatenate([d['y'] for d in tr])
                lr = make_pipeline(StandardScaler(), LogisticRegression(max_iter=3000)).fit(X, y)
                res['auc_simple_lr'] = float(np.mean([auc(lr.decision_function(d['X'][:, cols]), d['y']) for d in te]))
                Xa = np.vstack([d['X'] for d in tr])
                lra = make_pipeline(StandardScaler(), LogisticRegression(max_iter=3000)).fit(Xa, y)
                res['auc_all_lr'] = float(np.mean([auc(lra.decision_function(d['X']), d['y']) for d in te]))
                res['auc_bp'] = float(np.mean([auc(d['bp'], d['y']) for d in te]))
                for s in ['degW_sum', 'out1_sum', 'out2_sum', 'degL_sum']:
                    v = np.array([auc(d['X'][:, FEATS.index(s)], d['y']) for d in te]); res['auc_' + s] = float(v.mean())
                print(json.dumps({k: (round(v, 3) if isinstance(v, float) else v) for k, v in res.items()}), flush=True)
                with open(outf, 'a') as fo: fo.write(json.dumps(res) + '\n')
