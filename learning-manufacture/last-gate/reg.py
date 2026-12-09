# Random d-regular 3-uniform curricula (configuration model, simple), filters, exact DT depth via dt2.
import sys, random, itertools, subprocess, os
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from natpair import packings_unions, gf_solvable
HERE = os.path.dirname(os.path.abspath(__file__))
def regular(n, d, rng):
    while True:
        pts = [v for v in range(n) for _ in range(d)]; rng.shuffle(pts)
        C = [tuple(sorted(pts[3*i:3*i+3])) for i in range(len(pts)//3)]
        if all(len(set(t)) == 3 for t in C) and len(set(C)) == len(C): return C
def half_weight(n, U):
    """True iff 1/2 * all-ones lies in conv(A) (no linear threshold separator)."""
    U = list(U); X = np.array([[(u >> i) & 1 for i in range(n)] for u in U], dtype=float).T
    r = linprog(np.zeros(len(U)), A_eq=np.vstack([X, np.ones((1, len(U)))]), b_eq=np.r_[0.5*np.ones(n), 1.0],
                bounds=(0, None), method='highs')
    return r.status == 0
def run_dt(n, U):
    s = ''.join('1' if x in U else '0' for x in range(1 << n))
    return subprocess.run([os.path.join(HERE, 'dt2')], input=f'{n}\n{s}\n', capture_output=True, text=True).stdout.split()
if __name__ == '__main__':
    n, d, trials, seed = map(int, sys.argv[1:5]); rng = random.Random(seed)
    st = dict(tried=0, cover=0, gf2=0, gf3=0, halfw=0, kept=0)
    for _ in range(trials):
        C = regular(n, d, rng); st['tried'] += 1
        U = packings_unions(n, C)
        if (1 << n) - 1 in U: st['cover'] += 1; continue
        if not gf_solvable(n, C, 2): st['gf2'] += 1; continue
        if not gf_solvable(n, C, 3): st['gf3'] += 1; continue
        if not half_weight(n, U): st['halfw'] += 1; continue
        st['kept'] += 1; out = run_dt(n, U)
        print(f'n={n} d={d} kept#{st["kept"]}: |A|={len(U)} DT={out[0]} kappa1={out[1]} mincodim={out[2]}', flush=True)
    print(st, flush=True)
