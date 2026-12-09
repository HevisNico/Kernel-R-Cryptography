# Exact cross-checks on tiny F (C_F with <= 20 ports, so the repo's enumerative half_weight applies):
#  exact cover(C_F) <=> F sat;  repo half_weight <=> column generation <=> BLP(F);
#  repo gf_solvable <=> gf_solv_fast;  3-uniform image: exact cover and GF/half-weight unchanged.
import sys, random, itertools
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from gadget import *
rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
bad = 0; cnt = dict(tot=0, unsat=0, hw=0, gf2=0, gf3=0)
for trial in range(300):
    pred = rng.choice(['maj3', 'xor3', 'or3', 'nae3', 'oneinthree'])
    if pred == 'or3': PRED['or3'] = (3, lambda z: any(z))
    if pred == 'nae3': PRED['nae3'] = (3, lambda z: 0 < sum(z) < 3)
    if pred == 'oneinthree': PRED['oneinthree'] = (3, lambda z: sum(z) == 1)
    nv = rng.choice([3, 4]); m = 2 if nv == 4 else rng.choice([1, 2])
    F = random_csp(pred, nv, m, rng)
    if any(len(sat) == 0 for _, sat in F): continue
    N, C, kind, ports = gadget(F, nv)
    if N > 20: continue
    cnt['tot'] += 1
    sat = csp_sat(F, nv); ec = has_exact_cover(N, C)
    hw_repo = half_weight(N, packings_unions(N, C))
    hw_cg, _ = half_weight_cg(N, C, all_var_con_seeds(kind))
    b = blp(F, nv)
    g2r, g3r = gf_solvable(N, C, 2), gf_solvable(N, C, 3)
    g2f, g3f = gf_solv_fast(N, C, 2), gf_solv_fast(N, C, 3)
    N3, C3, tag, _ = three_uniform(N, C, owners(kind, ports))
    ec3 = has_exact_cover(N3, C3); g23, g33 = gf_solv_fast(N3, C3, 2), gf_solv_fast(N3, C3, 3)
    hw3, _ = half_weight_cg(N3, C3)
    ok = (sat == ec == ec3) and (hw_repo == hw_cg == b == hw3) and (g2r == g2f == g23) and (g3r == g3f == g33)
    ok = ok and all(len(L) == 3 for L in C3)
    cnt['unsat'] += (not sat); cnt['hw'] += hw_repo; cnt['gf2'] += g2r; cnt['gf3'] += g3r
    if not ok:
        bad += 1; print('MISMATCH', pred, F, sat, ec, ec3, hw_repo, hw_cg, b, hw3, g2r, g2f, g23, g3r, g3f, g33)
print(cnt, 'mismatches:', bad)
