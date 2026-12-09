# Repo predicates at unsatisfiable densities: build C_F (and 3-uniform C3_F), test the filters.
# usage: python3 medium_check.py PRED nv m trials seed [hwcap]
import sys, random, time
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from gadget import *
pred, nv, m, trials, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
hwcap = int(sys.argv[6]) if len(sys.argv) > 6 else 150
rng = random.Random(seed); st = dict(unsat=0, ec=0, gf2=0, gf3=0, gf5=0, lp=0, blp=0, hw=0, hw_unk=0, u3_ec=0, u3_gf2=0, u3_gf3=0)
for t in range(trials):
    if pred == 'ext':
        F, NV = ext_majxor(nv, m, rng, r=3)
    else:
        F = random_csp(pred, nv, m, rng); NV = nv
    if csp_sat(F, NV): continue
    st['unsat'] += 1; t0 = time.time()
    N, C, kind, ports = gadget(F, NV)
    deg = [0] * N
    for L in C:
        for p in L: deg[p] += 1
    st['ec'] += has_exact_cover(N, C)
    st['gf2'] += gf_solv_fast(N, C, 2); st['gf3'] += gf_solv_fast(N, C, 3); st['gf5'] += gf_solv_fast(N, C, 5)
    b = blp(F, NV); st['blp'] += b
    lp = lp_feasible(N, C); st['lp'] += lp
    if b:
        err, npk, ispack, wsum = hw_certificate(F, NV, N, C, kind)
        hw = (err < 1e-6 and ispack and abs(wsum - 1) < 1e-9); it = f'cert {npk} packings, err {err:.1e}'
        st['hw'] += hw
    elif not lp:
        hw = False; it = 'LP-infeasible certifies failure'
    else:
        hw, it = half_weight_cg(N, C, all_var_con_seeds(kind), maxit=hwcap)
        if hw is None: st['hw_unk'] += 1
        else: st['hw'] += hw
    N3, C3, tag, _ = three_uniform(N, C, owners(kind, ports))
    if N3 <= 7000:
        st['u3_ec'] += has_exact_cover(N3, C3); st['u3_gf2'] += gf_solv_fast(N3, C3, 2); st['u3_gf3'] += gf_solv_fast(N3, C3, 3)
    else: st.setdefault('u3_skipped', 0); st['u3_skipped'] += 1
    print(f'{pred} nv={NV} m={len(F)} ports={N} lessons={len(C)} maxdeg={max(deg)} mindeg={min(deg)} | 3-unif ports={N3} lessons={len(C3)} | blp={b} hw={hw} ({it}) lp={lp} {time.time()-t0:.1f}s', flush=True)
print(pred, nv, m, st)
