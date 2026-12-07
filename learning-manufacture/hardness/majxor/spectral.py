"""Polynomial-time correlation attack on planted MAJ5∘XOR_2 (1-resilient: each output's block parity
x_a+x_b agrees with y_j w.p. 11/16).  Signed graph: edge (a,b) weight (-1)^{y_j} per block; Bethe-Hessian
H = (eta^2-1)I - eta*A + D, eta = sqrt(mean degree); estimate sigma = sign of the eigenvector of the
smallest eigenvalue.  Reports overlap |<sign v, sigma>|/n.  For r=3 the same graph would need hyperedges
(3-XOR); as a control we run the r=2-style graph on pairs inside r=3 blocks (expected overlap ~0).
usage: spectral.py r n delta seed"""
import sys, numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla, json
r, n, d, seed = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4])
rng = np.random.default_rng(seed); m = int(round(d * n))
x = rng.integers(0, 2, n)
S = np.array([rng.choice(n, 5 * r, replace=False) for _ in range(m)])
z = np.stack([x[S[:, t * r:(t + 1) * r]].sum(1) & 1 for t in range(5)], 1)
y = (z.sum(1) >= 3).astype(int); s = 1 - 2 * y
rows, cols, vals = [], [], []
for t in range(5):
    blk = S[:, t * r:(t + 1) * r]
    for i in range(r):
        for k in range(i + 1, r):
            rows += [blk[:, i], blk[:, k]]; cols += [blk[:, k], blk[:, i]]; vals += [s, s]
rows, cols, vals = map(np.concatenate, (rows, cols, vals))
A = sp.csr_matrix((vals.astype(float), (rows, cols)), shape=(n, n))
deg = np.asarray(abs(A).sum(1)).ravel(); eta = np.sqrt(deg.mean())
H = (eta ** 2 - 1) * sp.identity(n) - eta * A + sp.diags(deg)
w, v = sla.eigsh(H, k=1, sigma=-eta * 2, which='LM') if False else sla.eigsh(H, k=1, which='SA', tol=1e-6, maxiter=20000)
sig = 1 - 2 * x; est = np.sign(v[:, 0]); est[est == 0] = 1
ov = abs(est @ sig) / n
# rounding: per-output vote cleanup is not attempted; also report fraction of outputs predicted
print(json.dumps(dict(r=r, n=n, delta=d, seed=seed, mean_deg=float(deg.mean()), lam=float(w[0]), overlap=float(ov))))
# ---- clean-up: parallel greedy flips on #satisfied outputs (vectorised), from the spectral estimate
def cleanup(xh, rounds=400):
    best = None
    for it in range(rounds):
        zh = np.stack([xh[S[:, t * r:(t + 1) * r]].sum(1) & 1 for t in range(5)], 1)
        cnt = zh.sum(1); sat = ((cnt >= 3).astype(int) == y)
        if sat.all(): return xh, it, 1.0
        gain = np.zeros(n)
        for t in range(5):
            newcnt = cnt + 1 - 2 * zh[:, t]
            g = ((newcnt >= 3).astype(int) == y).astype(int) - sat
            for i in range(r): np.add.at(gain, S[:, t * r + i], g)
        cand = np.nonzero(gain > 0)[0]
        if len(cand) == 0: break
        flip = cand[rng.random(len(cand)) < 0.3] if len(cand) > 1 else cand
        xh = xh.copy(); xh[flip] ^= 1
    return xh, it, sat.mean()
for cand0 in ((est < 0).astype(int), (est > 0).astype(int)):
    xh, it, fr = cleanup(cand0)
    if fr == 1.0: break
print(json.dumps(dict(cleanup_rounds=it, frac_outputs_sat=float(fr), bits_equal_planted=float((xh == x).mean()))))
