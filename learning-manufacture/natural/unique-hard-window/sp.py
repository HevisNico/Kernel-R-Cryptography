"""Attack 1: survey propagation (warning-propagation surveys, y=inf) with decimation on the exact cover of W
by curriculum triples inside W. Also BP (solution-counting measure) for comparison, and SP->BP / SP->CaDiCaL hybrids.

Factor graph: variable x_j in {0,1} per triple inside W; constraint per port of W: exactly one incident x_j = 1.
Warnings u_{p->j} in {force1, force0, free}; surveys eta_{j->p} = (q1, q0, q*) = prob that triple j is frozen to 1 / 0 /
unfrozen by its other two ports (contradictions removed)."""
import sys, time, json, threading, os
import numpy as np
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import Inst, auc, check

EPS = 1e-12


def _excl_logsum(vals, E, w):
    """for each edge e at port E[e]: sum over other edges at same port of vals."""
    S = np.bincount(E, weights=vals, minlength=w)
    return S[E] - vals


class Solver:
    def __init__(s, I):
        s.I = I; s.les = I.les; s.m = I.m; s.w = I.w; s.E = s.les.reshape(-1)
        s.inc = [np.array(x, dtype=np.int64) for x in I.inc]

    # ---------- state ----------
    def reset(s):
        s.alive = np.ones(s.m, bool); s.covered = np.zeros(s.w, bool); s.chosen = []

    def choose(s, j):
        if not s.alive[j]: return False
        T = s.les[j]
        if s.covered[T].any(): return False
        s.chosen.append(int(j)); s.covered[T] = True
        for p in T: s.alive[s.inc[p]] = False
        return True

    def kill(s, j):
        s.alive[j] = False

    def up(s):
        """unit propagation; returns False on contradiction"""
        while True:
            cnt = np.bincount(s.E, weights=np.repeat(s.alive, 3).astype(float), minlength=s.w)
            unc = ~s.covered
            if np.any(unc & (cnt == 0)): return False
            forced = np.where(unc & (cnt == 1))[0]
            if len(forced) == 0: return True
            for p in forced:
                if s.covered[p]: continue
                js = s.inc[p][s.alive[s.inc[p]]]
                if len(js) != 1: return False
                if not s.choose(js[0]): return False

    def done(s):
        return bool(s.covered.all())

    # ---------- SP ----------
    def sp(s, eta=None, iters=600, tol=1e-4, damp=0.6, rng=None, nostar=False):
        m, w, E = s.m, s.w, s.E
        a3 = np.repeat(s.alive, 3)
        if eta is None:
            rng = rng or np.random.default_rng(0)
            x = rng.random((3 * m, 3))
            if nostar: x[:, 2] = 0
            eta = x / x.sum(1, keepdims=True)
        eta = eta.copy(); eta[~a3] = (0., 1., 0.)
        conv = False
        for it in range(iters):
            q1 = np.clip(eta[:, 0], 0, 1 - 1e-9); q0 = np.clip(eta[:, 1], EPS, 1)
            lA = _excl_logsum(np.log1p(-q1), E, w)          # log prod_{others}(1-q1)
            S = _excl_logsum(q1 / (1 - q1), E, w)          # sum_{others} q1/(1-q1)
            l0 = _excl_logsum(np.log(q0), E, w)            # log prod_{others} q0
            # u_{p->j}: force1 = prod q0 ; force0 = A*S ; free = A - prod q0 ; normalise by A(1+S)
            f1 = np.exp(l0 - lA) / (1 + S)
            f0 = S / (1 + S)
            fs = np.clip(1 - f1 - f0, 0, 1)
            U = np.stack([f1, f0, fs], 1).reshape(m, 3, 3)  # [triple, slot, (1,0,*)]
            # eta_{j->p} from other two slots
            new = np.empty_like(U)
            for sl in range(3):
                a = U[:, (sl + 1) % 3]; b = U[:, (sl + 2) % 3]
                F1 = a[:, 0] * b[:, 0] + a[:, 0] * b[:, 2] + a[:, 2] * b[:, 0]
                F0 = a[:, 1] * b[:, 1] + a[:, 1] * b[:, 2] + a[:, 2] * b[:, 1]
                FS = a[:, 2] * b[:, 2]
                Z = F1 + F0 + FS + 1e-300
                new[:, sl] = np.stack([F1 / Z, F0 / Z, FS / Z], 1)
            new = new.reshape(3 * m, 3); new[~a3] = (0., 1., 0.)
            nxt = damp * eta + (1 - damp) * new
            d = np.max(np.abs(nxt - eta)[a3]) if a3.any() else 0.
            eta = nxt
            if d < tol: conv = True; break
        # biases from all three warnings
        Wp = np.ones(m); Wm = np.ones(m); W0 = np.ones(m)
        # P(no force0 among 3)=prod(1-u0), P(no force1)=prod(1-u1), P(all free)=prod u*
        nf0 = np.prod(1 - U[:, :, 1], 1); nf1 = np.prod(1 - U[:, :, 0], 1); allf = np.prod(U[:, :, 2], 1)
        Wp_ = nf0 - allf; Wm_ = nf1 - allf
        Z = Wp_ + Wm_ + allf + 1e-300
        Wp, Wm, W0 = Wp_ / Z, Wm_ / Z, allf / Z
        Wp[~s.alive] = 0; Wm[~s.alive] = 0; W0[~s.alive] = 0
        s.sp_conv = conv; s.sp_it = it
        # complexity (Bethe free entropy of the SP measure, y=inf): sum_p log Zp + sum_j log Zj - sum_edges log Zjp
        q1 = np.clip(eta[:, 0], 0, 1 - 1e-9); q0 = np.clip(eta[:, 1], EPS, 1)
        unc = ~s.covered
        lAall = np.bincount(E, weights=np.log1p(-q1), minlength=w); Sall = np.bincount(E, weights=q1 / (1 - q1), minlength=w)
        l0all = np.bincount(E, weights=np.log(q0), minlength=w)
        Zp = np.exp(lAall) * (1 + Sall) - np.exp(l0all)
        Zj = (Wp_ + Wm_ + allf)
        u = U.reshape(3 * m, 3)
        Zjp = 1 - eta[:, 0] * u[:, 1] - eta[:, 1] * u[:, 0]
        cplx = np.sum(np.log(np.maximum(Zp[unc], 1e-300))) + np.sum(np.log(np.maximum(Zj[s.alive], 1e-300))) - np.sum(np.log(np.maximum(Zjp[a3], 1e-300)))
        s.complexity = float(cplx)
        return eta, Wp, Wm, W0

    # ---------- BP (uniform measure over exact covers) ----------
    def bp(s, r=None, iters=300, damp=0.5, tol=1e-6):
        m, w, E = s.m, s.w, s.E
        a3 = np.repeat(s.alive, 3)
        r = np.ones(3 * m) if r is None else r.copy(); r[~a3] = 0
        for it in range(iters):
            Sx = np.maximum(_excl_logsum(r, E, w), 1e-300)
            lm = -np.log(Sx).reshape(m, 3); tot = lm.sum(1)
            new = np.exp(np.clip((tot[:, None] - lm).reshape(-1), -50, 50)); new[~a3] = 0
            nr = damp * r + (1 - damp) * new
            d = np.max(np.abs(np.log((nr + 1e-300) / (r + 1e-300)))[a3]) if a3.any() else 0
            r = nr
            if d < tol: break
        Sx = np.maximum(_excl_logsum(r, E, w), 1e-300)
        lmarg = -np.log(Sx).reshape(m, 3).sum(1); lmarg[~s.alive] = -np.inf
        return r, lmarg


def decimate(I, method='sp', noise=0.0, seed=0, tlim=60, mode='one1'):
    """Decimation guided by SP (W+ bias, nostar init, warm start) or BP marginals.
    mode 'one1': each step set the single highest-score triple to 1, then UP.
    noise>0: pick among top-5 with prob ~ exp(score/noise) (randomised restarts)."""
    S = Solver(I); S.reset(); rng = np.random.default_rng(seed); t0 = time.time()
    if not S.up(): return dict(ok=False, stage='up0')
    eta = None; r = None; steps = 0; triv = 0
    while not S.done():
        if time.time() - t0 > tlim: return dict(ok=False, stage='timeout', covered=float(S.covered.mean()))
        if method == 'sp':
            eta, Wp, Wm, W0 = S.sp(eta, rng=rng, nostar=True)
            if W0[S.alive].mean() > 0.5: triv += 1   # trivial fixed point: fall back to BP for this step
            score = Wp.copy() if W0[S.alive].mean() <= 0.5 else S.bp()[1]
        else:
            r, score = S.bp(r)
        score = np.where(S.alive, score, -np.inf)
        if noise > 0:
            top = np.argsort(-score)[:5]; sc = score[top]
            sc = sc - sc.max(); pr = np.exp(sc / noise); pr /= pr.sum(); j = int(rng.choice(top, p=pr))
        else:
            j = int(np.argmax(score))
        steps += 1
        if not S.choose(j) or not S.up():
            return dict(ok=False, stage='conflict', covered=float(S.covered.mean()), steps=steps, triv=triv)
    return dict(ok=check(I.les, I.w, S.chosen), steps=steps, triv=triv)


def cadical_residual(I, S, budget, tl):
    from pysat.solvers import Cadical153
    alive = np.where(S.alive)[0]; vid = {int(j): i + 1 for i, j in enumerate(alive)}
    sol = Cadical153()
    for p in np.where(~S.covered)[0]:
        l = [vid[int(j)] for j in S.inc[p] if S.alive[j]]
        if not l: sol.delete(); return False
        sol.add_clause(l)
        for a in range(len(l)):
            for b in range(a + 1, len(l)): sol.add_clause([-l[a], -l[b]])
    sol.conf_budget(budget); t = threading.Timer(tl, sol.interrupt); t.start()
    r = sol.solve_limited(expect_interrupt=True); t.cancel()
    ok = False
    if r:
        mdl = sol.get_model(); chosen = S.chosen + [int(alive[v - 1]) for v in mdl if v > 0]
        ok = check(I.les, I.w, chosen)
    sol.delete(); return ok



def cadical_phases(I, score, budget=300000, tl=30):
    from pysat.solvers import Cadical153
    sol = Cadical153()
    for lst in I.inc:
        l = [j + 1 for j in lst]; sol.add_clause(l)
        for a in range(len(l)):
            for b in range(a + 1, len(l)): sol.add_clause([-l[a], -l[b]])
    if score is not None:
        pos = set(np.argsort(-score)[:I.w // 3].tolist())
        sol.set_phases([(j + 1) if j in pos else -(j + 1) for j in range(I.m)])
    sol.conf_budget(budget); t = threading.Timer(tl, sol.interrupt); t.start()
    t0 = time.time(); r = sol.solve_limited(expect_interrupt=True); dt = time.time() - t0; t.cancel()
    c = sol.accum_stats().get('conflicts', 0); sol.delete()
    return dict(ok=bool(r), conflicts=int(c), time=round(dt, 2))


RESTARTS = 8


def one(args):
    n, c, seed = args
    I = Inst(n, c, seed)
    S = Solver(I); S.reset()
    t0 = time.time()
    eta, Wp, Wm, W0 = S.sp(rng=np.random.default_rng(seed), nostar=True, iters=2000)
    conv, cplx, triv = S.sp_conv, S.complexity, float(W0.mean())
    eta2, Wp2, Wm2, W02 = S.sp(rng=np.random.default_rng(seed), nostar=False, iters=2000)
    _, lm = S.bp(iters=1000)
    out = dict(n=n, c=c, seed=seed, w=I.w, m=I.m, sp_conv=bool(conv), sp_W0=triv, sigma_per_port=cplx / I.w,
               rand_init_trivial=bool(W02.mean() > 0.5),
               auc_sp=auc(Wp, I.isP), auc_bp=auc(lm, I.isP))
    tl = 30 if n <= 300 else 90
    sp_ok = []; bp_ok = []
    for r in range(RESTARTS):
        nz = 0.0 if r == 0 else 0.05
        sp_ok.append(bool(decimate(I, 'sp', nz, seed + r, tl)['ok']))
        bp_ok.append(bool(decimate(I, 'bp', nz, seed + r, tl)['ok']))
    out['sp_dec0'] = sp_ok[0]; out['sp_dec_any'] = any(sp_ok); out['sp_dec_rate'] = float(np.mean(sp_ok))
    out['bp_dec0'] = bp_ok[0]; out['bp_dec_any'] = any(bp_ok); out['bp_dec_rate'] = float(np.mean(bp_ok))
    out['cad_plain'] = cadical_phases(I, None)
    out['cad_sp'] = cadical_phases(I, Wp)
    out['time'] = round(time.time() - t0, 1)
    return out


if __name__ == "__main__":
    ns = [int(x) for x in sys.argv[1].split(',')]; cs = [float(x) for x in sys.argv[2].split(',')]
    reps = int(sys.argv[3]); outf = sys.argv[4]
    jobs = [(n, c, 100000 + 1000 * int(10 * c) + n * 7 + 31 * r) for n in ns for c in cs for r in range(reps)]
    with Pool(4) as pool, open(outf, 'a') as f:
        for o in pool.imap_unordered(one, jobs):
            f.write(json.dumps(o) + '\n'); f.flush()
            print(o['n'], o['c'], 'W0', round(o['sp_W0'], 2), 'Sig', round(o['sigma_per_port'], 3), 'aucSP', round(o['auc_sp'], 3),
                  'aucBP', round(o['auc_bp'], 3), 'spdec', o['sp_dec_rate'], 'bpdec', o['bp_dec_rate'],
                  'cad', o['cad_plain']['ok'], o['cad_plain']['conflicts'], 'cadSP', o['cad_sp']['ok'], o['cad_sp']['conflicts'], o['time'], flush=True)
