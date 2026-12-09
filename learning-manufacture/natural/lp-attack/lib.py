"""LP attacks on the natural key. Instances come from the generator of natural/unique-hard-window/common.py with the
seeds of that study (seed_of below is copied from natural/unique-hard-window/cell.py), so the keys at a given (n, c, i)
are exactly the keys measured there.

The attacker sees the curriculum triples inside W (in sorted order) and W, never the lived order. A secret is an exact
cover of W by those triples. Relaxations and procedures:
  plain_lp   A x = 1, 0 <= x <= 1, random objective (HiGHS dual simplex: returns a vertex).
  sa1        Sherali-Adams level 1 of the same system (pair variables y_st = x_s x_t), optionally restricted to pairs
             at distance <= r in the triple-intersection graph (a valid relaxation between LP and full SA-1).
  fix_round  LP + iterated fixing: solve, fix every coordinate at 1 (or the largest one), propagate unit ports,
             re-solve; no backtracking. Polynomial (at most N/3 LP solves). Mode 'centre' fixes the argmax of an
             approximate analytic centre instead of a vertex.
  probe      LP probing: remove every triple whose fixing to 1 makes the (unit-propagated) residual LP infeasible,
             to a fixed point, then the plain LP on the surviving triples. Every removal is sound."""
import os, sys, numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack, hstack, identity, csr_matrix

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'unique-hard-window'))
from common import Inst, check  # noqa: E402

EPS = 1e-6


def seed_of(n, c, i): return 1000003 * n + 7919 * int(round(c * 100)) + i


def key(n, c, i):
    I = Inst(n, c, seed_of(n, c, i))
    order = sorted(range(I.m), key=lambda j: tuple(I.les[j]))   # publish sorted
    les = I.les[order]; isP = I.isP[order]
    return I, les, isP


def incidence(les, w):
    m = len(les)
    r = les.reshape(-1); cc = np.repeat(np.arange(m), 3)
    return coo_matrix((np.ones(3 * m), (r, cc)), shape=(w, m)).tocsr()


def frac(x):
    return np.minimum(np.abs(x), np.abs(1 - x)) > EPS


def lp(A, b, cost):
    res = linprog(cost, A_eq=A, b_eq=b, bounds=(0, 1), method='highs-ipm')   # with crossover: a vertex
    return res.x if res.status == 0 else None


def plain_lp(les, w, rng):
    A = incidence(les, w)
    return lp(A, np.ones(w), rng.random(len(les)))


def fix_round(les, w, rng, mode='ones'):
    """Iterated fixing without backtracking. mode 'ones': fix all coordinates at 1 (else the argmax);
    mode 'max': fix only the argmax each round. Returns (chosen triple indices or None, number of LP solves)."""
    alive_t = np.ones(len(les), bool); covered = np.zeros(w, bool); chosen = []; solves = 0

    def take(j):
        chosen.append(j); covered[les[j]] = True
        hit = covered[les].any(axis=1); alive_t[hit] = False

    while not covered.all():
        # unit propagation on the residual system
        changed = True
        while changed:
            changed = False
            idx = np.where(alive_t)[0]
            cnt = np.zeros(w, int); np.add.at(cnt, les[idx].reshape(-1), 1)
            open_p = ~covered
            if (open_p & (cnt == 0)).any(): return None, solves
            units = np.where(open_p & (cnt == 1))[0]
            if len(units):
                p = units[0]
                j = idx[(les[idx] == p).any(axis=1)][0]
                take(j); changed = True
        if covered.all(): break
        idx = np.where(alive_t)[0]; ports = np.where(~covered)[0]
        pm = -np.ones(w, int); pm[ports] = np.arange(len(ports))
        A = incidence(pm[les[idx]], len(ports))
        if mode == 'centre':
            x, k = centre(A, rng); solves += k
        else:
            x = lp(A, np.ones(len(ports)), rng.random(len(idx))); solves += 1
        if x is None: return None, solves
        ones = np.where(x > 1 - EPS)[0]
        if mode == 'ones' and len(ones):
            for j in idx[ones]:
                if alive_t[j]: take(j)
        else:
            take(idx[int(np.argmax(x))])
    return chosen, solves


def centre(A, rng, K=8, iters=40):
    """Approximate analytic centre of {A x = 1, 0 <= x <= 1}: start from the mean of K random vertices, then damped
    Newton on sum(log x + log(1 - x)) restricted to the coordinates positive at that start (others stay at 0).
    Returns (x, number of LP solves)."""
    from scipy.sparse.linalg import spsolve
    w, m = A.shape; b = np.ones(w)
    xs = [lp(A, b, rng.random(m)) for _ in range(K)]
    if any(x is None for x in xs): return None, K
    x0 = np.mean(xs, axis=0)
    sup = np.where((x0 > EPS) & (x0 < 1 - EPS))[0]; fixed1 = x0 >= 1 - EPS
    if len(sup) == 0: return x0, K
    As = A[:, sup].tocsc(); z = x0[sup].copy()
    for _ in range(iters):
        g = 1 / z - 1 / (1 - z); h = 1 / z ** 2 + 1 / (1 - z) ** 2; hi = 1 / h
        M = (As @ (As.multiply(hi[None, :]).T)).tocsc() + 1e-10 * identity(w, format='csc')
        lam = spsolve(M, As @ (hi * g))
        dz = hi * (g - As.T @ lam)
        if np.abs(dz).max() < 1e-10: break
        t = 1.0
        neg = dz < 0; pos = dz > 0
        if neg.any(): t = min(t, 0.95 * np.min(z[neg] / -dz[neg]))
        if pos.any(): t = min(t, 0.95 * np.min((1 - z[pos]) / dz[pos]))
        z = z + t * dz
    x = np.where(fixed1, 1.0, 0.0); x[sup] = z
    return x, K


def neighbours(les, w):
    inc = [[] for _ in range(w)]
    for j, t in enumerate(les):
        for p in t: inc[p].append(j)
    return inc


def sa1(les, w, rng, radius=None, method='highs-ipm', time_limit=3600.0, chain=False, ycost=0.0):
    """Sherali-Adams level 1 for {A x = 1, 0 <= x <= 1}. Variables x_s and y_st (s < t, s and t disjoint).
    Rows: for each s and each port v not in s (v within the radius ball if radius is set):
        sum_{t ni v, t disjoint from s} y_st = x_s
    (row v times x_s; the (1 - x_s) products follow from A x = 1), y_st >= x_s + x_t - 1, y >= 0.
    y_st <= x_s, x_t are implied by the rows (use a port of t for s and vice versa). Returns the x part of a vertex for a random objective on x."""
    m = len(les); inc = neighbours(les, w)
    sets = [set(map(int, t)) for t in les]
    if radius is None:
        ball_ports = [set(range(w)) - sets[s] for s in range(m)]
    else:
        ball_ports = []
        for s in range(m):
            front = {s}; seen = {s}
            for _ in range(radius - 1):
                nxt = set()
                for a in front:
                    for p in les[a]:
                        nxt.update(inc[p])
                nxt -= seen; seen |= nxt; front = nxt
            ports = set()
            for a in seen: ports.update(map(int, les[a]))
            ball_ports.append(ports - sets[s])
    pair = {}
    rows_r, rows_c, rows_v = [], [], []
    nrow = 0

    def yv(s, t):
        a, b = (s, t) if s < t else (t, s)
        k = pair.get((a, b))
        if k is None:
            k = m + len(pair); pair[(a, b)] = k
        return k

    # chain=True: equivalent sparser form R_s(v1) = x_s, R_s(v_i) = R_s(v_{i-1}) (x_s in one row only), and in
    # x_s + x_t - y_st <= 1 the terms x_s, x_t are replaced by the equal sums R_s(v), R_t(u) with v in t, u in s.
    # IPX treats a column with many entries as dense; with chain=True no column of x is dense.
    R = {}; wit = {}
    for s in range(m):
        prev = None
        for v in sorted(ball_ports[s]):
            cur = [yv(s, t) for t in inc[v] if not (sets[t] & sets[s])]
            R[(s, v)] = cur
            for t in inc[v]:
                if not (sets[t] & sets[s]): wit.setdefault((s, t), v)
            if prev is None or not chain:
                rows_r.append(nrow); rows_c.append(s); rows_v.append(-1.0)
            else:
                for k in prev:
                    rows_r.append(nrow); rows_c.append(k); rows_v.append(-1.0)
            for k in cur:
                rows_r.append(nrow); rows_c.append(k); rows_v.append(1.0)
            nrow += 1; prev = cur
    nv = m + len(pair)
    A0 = incidence(les, w)
    A0 = hstack([A0, csr_matrix((w, len(pair)))]).tocsr()
    A1 = coo_matrix((rows_v, (rows_r, rows_c)), shape=(nrow, nv)).tocsr()
    A_eq = vstack([A0, A1]).tocsr(); b_eq = np.concatenate([np.ones(w), np.zeros(nrow)])
    # x_s + x_t - y_st <= 1
    P = len(pair); ur, uc, uv = [], [], []
    for row, ((a, b), k) in enumerate(pair.items()):
        for s_, t_ in ((a, b), (b, a)):
            v = wit.get((s_, t_)) if chain else None
            if v is None:
                ur.append(row); uc.append(s_); uv.append(1.0)
            else:
                for kk in R[(s_, v)]:
                    ur.append(row); uc.append(kk); uv.append(1.0)
        ur.append(row); uc.append(k); uv.append(-1.0)
    A_ub = coo_matrix((uv, (ur, uc)), shape=(P, nv)).tocsr()
    A_ub.sum_duplicates()
    cost = np.concatenate([rng.random(m), ycost * rng.random(P)])
    res = linprog(cost, A_ub=A_ub, b_ub=np.ones(P), A_eq=A_eq, b_eq=b_eq, bounds=(0, 1), method=method,
                  options=dict(time_limit=time_limit))
    info = dict(pairs=P, rows=int(A_eq.shape[0] + P), status=int(res.status))
    return (res.x[:m] if res.status == 0 else None), info


def verdict(x, isP):
    """(lived cover returned exactly, fraction of fractional coordinates)."""
    if x is None: return False, float('nan')
    f = frac(x)
    hit = (not f.any()) and np.array_equal(x > 0.5, isP)
    return bool(hit), float(f.mean())


def _propagate(les, inc, alive, covered, chosen):
    """Unit propagation on the exact-cover system (in place). Returns False on a port with no live triple."""
    stack = list(chosen)
    while True:
        while stack:
            j = stack.pop()
            for p in les[j]:
                for t in inc[p]:
                    if alive[t] and t != j:
                        alive[t] = False
        changed = False
        for p in range(len(inc)):
            if covered[p]: continue
            live = [t for t in inc[p] if alive[t]]
            if not live: return False
            if len(live) == 1:
                j = live[0]
                for q in les[j]: covered[q] = True
                stack.append(j); changed = True
        if not changed: return True


def _residual_feasible(les, inc, alive0, s, w):
    alive = alive0.copy(); covered = np.zeros(w, bool)
    for q in les[s]: covered[q] = True
    if not _propagate(les, inc, alive, covered, [s]): return False
    ports = np.where(~covered)[0]
    if len(ports) == 0: return True
    idx = np.where(alive)[0]
    idx = idx[~covered[les[idx]].any(axis=1)]
    pm = -np.ones(w, int); pm[ports] = np.arange(len(ports))
    A = incidence(pm[les[idx]], len(ports))
    return lp(A, np.ones(len(ports)), np.zeros(len(idx))) is not None


def probe(les, w, rng, rounds=50):
    """LP probing: for every live triple s, set x_s = 1, unit-propagate and test feasibility of the residual LP;
    if infeasible, s is in no exact cover and is removed. Repeat to a fixed point, then solve the plain LP on the
    surviving triples (random objective). Every such fixing is sound: the lived cover always survives.
    Returns (x on all triples or None, number of triples removed, rounds, LP solves)."""
    inc = neighbours(les, w); alive = np.ones(len(les), bool); removed = 0; solves = 0
    for r in range(rounds):
        gone = 0
        for s in np.where(alive)[0]:
            solves += 1
            if not _residual_feasible(les, inc, alive, s, w):
                alive[s] = False; gone += 1
        removed += gone
        if gone == 0: break
    idx = np.where(alive)[0]
    x = np.zeros(len(les))
    A = incidence(les[idx], w)
    xi = lp(A, np.ones(w), rng.random(len(idx)))
    if xi is None: return None, removed, r + 1, solves
    x[idx] = xi
    return x, removed, r + 1, solves
