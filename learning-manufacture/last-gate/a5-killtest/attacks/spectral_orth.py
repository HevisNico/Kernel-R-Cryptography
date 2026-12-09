"""Check of spectral_cert.py at m = Theta(n) with an ORTHOGONAL 4-dim standard representation of A5.
spectral_cert.py uses the integer basis e_i - e_4 of the sum-zero subspace, in which rho(g) is not orthogonal,
and the threshold m*d/n. For an orthogonal rep the Cauchy-Schwarz argument of spectral_cert.py gives
    SAT  ==>  ||A|| >= m^2 / (n_piv * P)        (n_piv = number of pivot variables, P = number of (u,v) pairs),
and on a linear host the planted ||A|| equals the largest pivot degree. Same instances as regime_theta()
(seed 2024, linear d = 4, 5 regular hosts, n = 60..360, one instance each)."""
import sys, random
import os as _os
_HERE = _os.path.dirname(_os.path.abspath(__file__))
sys.path.insert(0, _os.path.join(_HERE, '..', 'gadget'))  # a5lib.py
sys.path.insert(0, _HERE)
import numpy as np
import spectral_cert as SC, rankattack as RA, e4core_lin
from a5lib import G, phi, regular

B = np.zeros((5, 4))
for i in range(4): B[i][i] = 1; B[4][i] = -1
Q, _ = np.linalg.qr(B)                                   # orthonormal basis of the sum-zero subspace
RHO_O = np.array([Q.T @ RA.RHO5[g].astype(float) @ Q for g in range(G)])
print('max |rho rho^T - I|: orthogonal basis %.1e, integer basis of spectral_cert.py %.1f' % (
    max(np.abs(R @ R.T - np.eye(4)).max() for R in RHO_O),
    max(np.abs(R @ R.T - np.eye(4)).max() for R in RA.RHO4.astype(float))))
SC.RHO = RHO_O.astype(complex)
rng = random.Random(2024)
for d_ in (4, 5):
    for n in (60, 120, 240, 360):
        W = e4core_lin.make_linear(regular(n, d_, rng), rng); m = len(W)
        deg3 = np.bincount([w[2] for w in W], minlength=n); npiv = int((deg3 > 0).sum())
        x = [rng.randrange(G) for _ in range(n)]; bp = phi(W, x); br = [rng.randrange(G) for _ in W]
        Ap, P = SC.build_A(n, W, bp); Ar, _ = SC.build_A(n, W, br)
        thr = m * m / (npiv * P)
        print(f"d={d_} n={n:4d} m={m:4d} P={P:4d} | thr m^2/(n_piv P) {thr:5.2f} (spectral_cert.py: m*4/n {m*4/n:5.2f}) "
              f"| max pivot degree {deg3.max()} | ||A|| planted {Ap:5.2f} random {Ar:5.2f} "
              f"| refuted {int(Ar < thr)} false {int(Ap < thr)}", flush=True)
