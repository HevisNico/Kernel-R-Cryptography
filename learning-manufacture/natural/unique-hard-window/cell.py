"""Stage A per instance: generator stats, planted first moment E[Z] (exact, planted & degree-conditioned), UP core,
BP marginal AUC, DLX uniqueness (cap 2), BP decimation x8 restarts, SP decimation x R restarts (stop at first success).
Every cover found is verified (exact cover of W by curriculum triples inside W) and compared with P."""
import sys, os, json, time, math, subprocess, numpy as np
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import Inst, auc, check
from sp import Solver, decimate
from fin import E_ann_terms, E_cfg_terms, lse
HERE = os.path.dirname(os.path.abspath(__file__))

def seed_of(n, c, i): return 1000003 * n + 7919 * int(round(c * 100)) + i

def dlx(I, cap, tlim):
    inp = f"{I.w} {I.m}\n" + "".join(f"{a} {b} {d}\n" for a, b, d in I.les)
    res = subprocess.run([os.path.join(HERE, 'dlx'), str(cap), str(tlim)], input=inp, capture_output=True, text=True, timeout=tlim + 60)
    lines = res.stdout.strip().split("\n"); end = lines[-1].split(); assert end[0] == 'END'
    sols = [frozenset(int(x) for x in ln.split()) for ln in lines[:-1]]
    return sols, end[2] == '1', int(end[3])

def dec_run(I, method, noise, seed, tl):
    """wrap sp.decimate but also return the chosen set (re-implemented call to keep chosen)."""
    import sp as SPm
    S = SPm.Solver(I); S.reset(); rng = np.random.default_rng(seed); t0 = time.time()
    if not S.up(): return False, None
    eta = None; r = None
    while not S.done():
        if time.time() - t0 > tl: return False, None
        if method == 'sp':
            eta, Wp, Wm, W0 = S.sp(eta, rng=rng, nostar=True)
            score = Wp.copy() if W0[S.alive].mean() <= 0.5 else S.bp()[1]
        else:
            r, score = S.bp(r)
        score = np.where(S.alive, score, -np.inf)
        if noise > 0:
            top = np.argsort(-score)[:5]; sc = score[top]; sc = sc - sc.max(); pr = np.exp(sc / noise); pr /= pr.sum()
            j = int(rng.choice(top, p=pr))
        else:
            j = int(np.argmax(score))
        if not S.choose(j) or not S.up(): return False, None
    sol = frozenset(S.chosen)
    return check(I.les, I.w, sol), sol

def one(args):
    n, c, i, R_bp, R_sp, t_dlx, tl = args
    seed = seed_of(n, c, i); t0 = time.time()
    I = Inst(n, c, seed)
    Pidx = frozenset(np.where(I.isP)[0].tolist())
    assert check(I.les, I.w, Pidx) and len(Pidx) * 3 == I.w
    N, M = I.w, I.m - len(Pidx)
    out = dict(n=n, c=c, i=i, seed=seed, k=I.k, N=N, M=M, delta=M / N)
    # planted first moment
    out['lnEZ_ann'] = lse(list(E_ann_terms(N, M).values()))
    deg = np.zeros(N, int)
    for j in range(I.m):
        if j not in Pidx:
            for e in I.les[j]: deg[e] += 1
    w = [int(deg[I.les[j][0]] * deg[I.les[j][1]] * deg[I.les[j][2]]) for j in Pidx]
    out['lnEZ_cfg'] = lse(list(E_cfg_terms(N, M, w).values()))
    # UP core
    S = Solver(I); S.reset(); okup = S.up()
    out['up_core'] = float(1 - S.covered.mean()); out['up_contra'] = not okup
    # BP marginals AUC
    S = Solver(I); S.reset(); _, lm = S.bp(iters=1000)
    out['auc_bp'] = auc(lm, I.isP)
    top = set(np.argsort(-lm)[:len(Pidx)].tolist()); out['top_recall'] = len(top & Pidx) / len(Pidx)
    # DLX uniqueness
    if t_dlx > 0:
        sols, comp, nodes = dlx(I, 2, t_dlx)
        for s_ in sols: assert check(I.les, I.w, s_)
        out['dlx_n'] = len(sols); out['dlx_complete'] = comp; out['dlx_nodes'] = nodes
        out['dlx_second'] = any(s_ != Pidx for s_ in sols)
        if comp: assert Pidx in sols
    # decimation
    found = {}
    bp = []
    for r in range(R_bp):
        ok, sol = dec_run(I, 'bp', 0.0 if r == 0 else 0.05, seed + r, tl)
        bp.append(ok)
        if ok: found[sol] = True
    sp = []
    for r in range(R_sp):
        ok, sol = dec_run(I, 'sp', 0.0 if r == 0 else 0.05, seed + r, tl)
        sp.append(ok)
        if ok: found[sol] = True; break
    out['bp_succ'] = sum(bp); out['bp_runs'] = len(bp); out['sp_succ'] = sum(sp); out['sp_runs'] = len(sp)
    out['dec_found_P'] = Pidx in found; out['dec_found_other'] = any(s_ != Pidx for s_ in found)
    out['time'] = round(time.time() - t0, 1)
    return out

if __name__ == '__main__':
    ns = [int(x) for x in sys.argv[1].split(',')]; cs = [float(x) for x in sys.argv[2].split(',')]
    i0, i1 = map(int, sys.argv[3].split(':')); R_bp, R_sp = int(sys.argv[4]), int(sys.argv[5])
    t_dlx = float(sys.argv[6]); outf = sys.argv[7]; procs = int(sys.argv[8]) if len(sys.argv) > 8 else 3
    jobs = []
    for n in ns:
        tl = 60 if n <= 480 else 150
        for c in cs:
            for i in range(i0, i1): jobs.append((n, c, i, R_bp, R_sp, t_dlx, tl))
    with Pool(procs) as pool, open(outf, 'a') as f:
        for o in pool.imap_unordered(one, jobs):
            f.write(json.dumps(o) + '\n'); f.flush()
            print(o['n'], o['c'], o['i'], 'dlx', o.get('dlx_n'), o.get('dlx_complete'), 'EZ', round(math.exp(o['lnEZ_ann']), 3),
                  'auc', round(o['auc_bp'], 3), 'bp', o['bp_succ'], 'sp', o['sp_succ'], o['sp_runs'], 'oth', o['dec_found_other'], o['time'], flush=True)
