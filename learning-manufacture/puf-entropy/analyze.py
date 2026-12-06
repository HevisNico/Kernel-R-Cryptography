import sys, numpy as np, math
from scipy.optimize import minimize
np.set_printoptions(precision=3, suppress=True)
def H2(p):
    p = np.clip(p, 1e-12, 1-1e-12); return -(p*np.log2(p)+(1-p)*np.log2(1-p))
def plugin_entropy(rows):
    _, cnt = np.unique(rows, axis=0, return_counts=True); p = cnt/cnt.sum()
    return len(cnt), float(-(p*np.log2(p)).sum()), float(-np.log2(p.max()))
def expand(X):
    pr = X[:, 0::2]; t = X[:, 1::2]
    cols = [pr, t*pr]
    for i in range(3):
        for j in range(i+1, 3):
            m = pr[:, i]*pr[:, j]; d = (t[:, i]-t[:, j])*m
            cols += [m[:, None], d[:, None], np.abs(d)[:, None], (d**2)[:, None]]
    cols.append((pr.sum(1) == 3)[:, None]*1.)
    return np.hstack(cols)
class Logit:
    def fit(self, X, y, lam=1e-2):
        self.c = None
        if len(set(y)) < 2: self.c = y[0] if len(y) else 1; return self
        F = expand(X); self.mu = F.mean(0); self.sd = F.std(0)+1e-9; F = (F-self.mu)/self.sd
        F = np.hstack([F, np.ones((len(F), 1))])
        def f(w):
            s = F@w; l = np.logaddexp(0, s) - y*s
            g = F.T@(1/(1+np.exp(-s)) - y)
            return l.sum()+lam*w[:-1]@w[:-1], g+np.r_[2*lam*w[:-1], 0]
        self.w = minimize(f, np.zeros(F.shape[1]), jac=True, method='L-BFGS-B').x; return self
    def predict(self, X):
        if self.c is not None: return np.full(len(X), self.c)
        F = (expand(X)-self.mu)/self.sd; F = np.hstack([F, np.ones((len(F), 1))])
        return (F@self.w > 0).astype(int)
class KNN:
    def fit(self, X, y): self.X = X; self.y = y; return self
    def predict(self, X):
        if len(self.y) == 0: return np.ones(len(X), int)
        Z = lambda A: np.hstack([A[:, 0::2]*3, A[:, 1::2]*A[:, 0::2]])
        D = ((Z(X)[:, None, :]-Z(self.X)[None])**2).sum(-1)
        k = min(5, len(self.y)) if len(self.y) >= 5 else 1
        idx = np.argsort(D, 1)[:, :k]
        return (self.y[idx].mean(1) > .5).astype(int)
class MLP:
    def fit(self, X, y, H=16, it=400, seed=0):
        self.c = None
        if len(set(y)) < 2: self.c = y[0] if len(y) else 1; return self
        F = expand(X); self.mu = F.mean(0); self.sd = F.std(0)+1e-9; F = (F-self.mu)/self.sd
        r = np.random.default_rng(seed); W1 = r.normal(0, 1/np.sqrt(F.shape[1]), (F.shape[1], H)); b1 = np.zeros(H)
        w2 = r.normal(0, 1/np.sqrt(H), H); b2 = 0.; P = [W1, b1, w2, b2]; m = [0*p for p in P]; v = [0*p for p in P]
        for t in range(1, it+1):
            A = np.tanh(F@P[0]+P[1]); s = A@P[2]+P[3]; e = (1/(1+np.exp(-s))-y)/len(y)
            gA = np.outer(e, P[2])*(1-A**2)
            G = [F.T@gA+1e-3*P[0], gA.sum(0), A.T@e+1e-3*P[2], e.sum()]
            for i in range(4):
                m[i] = .9*m[i]+.1*G[i]; v[i] = .999*v[i]+.001*G[i]**2
                P[i] = P[i]-.01*(m[i]/(1-.9**t))/(np.sqrt(v[i]/(1-.999**t))+1e-8)
        self.P = P; return self
    def predict(self, X):
        if self.c is not None: return np.full(len(X), self.c)
        F = (expand(X)-self.mu)/self.sd; A = np.tanh(F@self.P[0]+self.P[1]); return ((A@self.P[2]+self.P[3]) > 0).astype(int)

def analyze(fn, ntarget=30, do_mlp=True):
    d = np.load(fn); R = (d['orc'] > 0).astype(int); C = d['orc']; traj = d['traj']; caps = d['caps']
    N, M = R.shape
    print(f'===== {fn}  devices={N} oracle challenges={M}')
    # ---- 1. entropy
    p = R.mean(0); unst = (p > 0) & (p < 1)
    pc = np.array([np.bincount(C[:, c], minlength=4)[:4]/N for c in range(M)])
    Hc = -(np.where(pc > 0, pc*np.log2(np.where(pc > 0, pc, 1)), 0)).sum(1)
    iu = np.triu_indices(N, 1)
    HD = ((R[:, None, :] != R[None]).mean(-1))[iu]
    mu, sd = HD.mean(), HD.std(); dof = mu*(1-mu)/sd**2 if sd > 0 else 0
    nd, Hpl, Hmin = plugin_entropy(R); ndc, Hplc, _ = plugin_entropy(C)
    st = np.round(np.c_[traj[:, 0, :], caps], 3); ns, Hs, Hsmin = plugin_entropy(st)
    stc = np.round(traj[:, 0, :], 2); nsc, Hsc, Hscmin = plugin_entropy(stc)
    print(f'[H] fire frac {R.mean():.3f}; unstable challenges {unst.sum()}/{M}; sum H2(p_c) = {H2(p).sum():.1f} bits; '
          f'sum min-ent = {(-np.log2(np.maximum(p,1-p))).sum():.1f}; count-response sum H = {Hc.sum():.1f}')
    print(f'[H] inter-device HD mean {mu:.4f} sd {sd:.4f} -> DoF {dof:.1f}; frac pairs HD=0: {(HD==0).mean():.3f}')
    print(f'[H] distinct binary response vectors {nd}/{N} (plug-in {Hpl:.2f} b, min-ent {Hmin:.2f} b); distinct count vectors {ndc}')
    print(f'[H] distinct post-history states (z,b,caps @1e-3): {ns}; coarse states (z,b @1e-2): {nsc}, plug-in {Hsc:.2f} b, min-ent {Hscmin:.2f} b')
    # ---- 2. budget
    dz = np.abs(np.diff(traj, axis=1)) > 1e-9           # N x K x 4 writer flags
    wq = dz.any(-1); nwrite = wq.sum(1)
    last = np.array([np.nonzero(w)[0].max()+1 if w.any() else 0 for w in wq])
    ws = (dz*np.array([1, 2, 4, 8])).sum(-1); sets = np.unique(ws[wq])
    room = np.array([[np.ceil(max(0, caps[i, j]-traj[i, 0, j])/0.6-1e-6) for j in range(3)] + [np.ceil(max(0, 1.1-traj[i, 0, 3])/0.1-1e-6)] for i in range(N)])
    fin = traj[:, -1]; capped = np.c_[fin[:, :3] >= caps-1e-9, fin[:, 3] >= 1.1-1e-9]
    nset = len(sets)+1  # + empty set
    K = traj.shape[1]-1
    S = (d['seqc'] > 0).astype(int); Sc = d['seqc']
    pseq = S.mean(0)
    print(f'[B] writing queries per device over {K}: mean {nwrite.mean():.1f}, median {np.median(nwrite):.0f}, max {nwrite.max()}; '
          f'last write at query: median {np.median(last):.0f}, 90% {np.percentile(last,90):.0f}, max {last.max()}')
    print(f'[B] full-dose room at start (sum of doses to caps): mean {room.sum(1).mean():.1f}, max {room.sum(1).max():.0f}; '
          f'at query {K}: frac z1,z2,z3,b capped = {capped.mean(0)}')
    print(f'[B] distinct non-empty writer sets observed {len(sets)} -> with empty {nset}; B = room x log2(#sets) = '
          f'{nwrite.mean():.1f} x {np.log2(nset):.2f} = {nwrite.mean()*np.log2(nset):.1f} bits (max-room {nwrite.max()*np.log2(nset):.1f}; dose-room {room.sum(1).max()*np.log2(16):.1f} using 16 sets)')
    for k in [5, 10, 20, 30, 50, 100]:
        nd1, h1, _ = plugin_entropy(S[:, :k]); nd2, h2, _ = plugin_entropy(Sc[:, :k])
        print(f'[B] seq transcript first {k}: distinct bin {nd1} ({h1:.2f} b), distinct count {nd2} ({h2:.2f} b); '
              f'sum per-pos H2 {H2(pseq[:k]).sum():.1f}; fire frac {S[:, :k].mean():.3f}')
    late = slice(max(last.max(), 0), K)
    if last.max() < K:
        print(f'[B] after query {last.max()} (all devices stopped writing): seq transcript positions unstable across devices: {((pseq[late]>0)&(pseq[late]<1)).sum()}/{K-last.max()}')
    # ---- 3. attacks
    Xor, Xseq = d['Xor'], d['Xseq']; tr = np.arange(M//2); te = np.arange(M//2, M)
    rng = np.random.default_rng(0); targets = rng.choice(N, ntarget, replace=False)
    ks = [0, 5, 10, 20, 30, 50, 100]; ko = [5, 10, 20, 30, 50, 100, 150]
    models = {'logit': Logit, 'knn': KNN}; 
    if do_mlp: models['mlp'] = MLP
    res = {}
    def acc(pred, y, mask=None):
        return float((pred == y).mean())
    for t in targets:
        others = np.setdiff1d(np.arange(N), t); yte = R[t, te]
        maj = (R[others][:, te].mean(0) > .5).astype(int)
        res.setdefault(('prior', 0), []).append(acc(maj, yte))
        res.setdefault(('chance', 0), []).append(max(yte.mean(), 1-yte.mean()))
        for k in ks:
            if k == 0: continue
            Xk, yk = Xseq[:k], S[t, :k]
            for nm, Mo in models.items():
                if nm == 'mlp' and k not in (20, 100): continue
                pr = Mo().fit(Xk, yk).predict(Xor[te])
                res.setdefault(('seq-'+nm, k), []).append(acc(pr, yte))
                res.setdefault(('seq-'+nm+'@others', k), []).append(float((pr[None] == R[others][:, te]).mean()))
                if nm == 'logit':
                    # held-out on the device's own *current* (post-query) behaviour is not observable; report train-dist test on seq challenges
                    pass
            # particle (model-based Bayesian) attacker: particles = other devices, filtered by sequential count transcript
            mism = (Sc[others, :k] != Sc[t, :k]).sum(1); surv = others[mism == mism.min()]
            pr = (R[surv][:, te].mean(0) > .5).astype(int)
            res.setdefault(('seq-particle', k), []).append(acc(pr, yte))
            res.setdefault(('n-surv', k), []).append(len(surv))
        for k in ko:
            Xk, yk = Xor[tr[:k]], R[t, tr[:k]]
            for nm, Mo in models.items():
                if nm == 'mlp' and k not in (20, 50, 150): continue
                pr = Mo().fit(Xk, yk).predict(Xor[te]); res.setdefault(('orc-'+nm, k), []).append(acc(pr, yte))
            mism = (R[others][:, tr[:k]] != R[t, tr[:k]]).sum(1); surv = others[mism == mism.min()]
            res.setdefault(('orc-particle', k), []).append(acc((R[surv][:, te].mean(0) > .5).astype(int), yte))
    # exact-copy limit: best possible = 1.0 ; device-specific bits: test challenges where target != population majority
    spec = []
    for t in targets:
        others = np.setdiff1d(np.arange(N), t); maj = (R[others][:, te].mean(0) > .5).astype(int); spec.append((maj != R[t, te]).sum())
    print(f'[A] target test bits differing from population majority: mean {np.mean(spec):.1f} of {len(te)} (max {max(spec)})')
    keys = sorted(set(k[0] for k in res))
    for nm in keys:
        line = ' '.join(f'k={k}:{np.mean(res[(n,k)]):.3f}' for (n, k) in sorted(res) if n == nm)
        print(f'[A] {nm:22s} {line}')
    return res
if __name__ == '__main__':
    for fn in sys.argv[1:]: analyze(fn)
