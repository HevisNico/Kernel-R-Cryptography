# CSP F -> natural exact-cover curriculum C_F (and its 3-uniform image C3_F); filter checks.
# Gadget: ports X_v, C_j, q[v,j,b]; lessons Var[v,b] = {X_v} + {q[v,j,b] : j ∋ v},
#         Con[j,a] = {C_j} + {q[S_j(i), j, 1-a_i]} for every a with P_j(a) = y_j.
# sigma: x_Var[v,b] = [z_v = b], x_Con[j,a] = [z_{S_j} = a]  (AND of k literals).
import sys, os, random, itertools, time
REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO)
from natpair import gf_solvable, lp_feasible, packings_unions   # repo filters (read-only import)
from reg import half_weight
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from pysat.solvers import Solver

def maj(z): return 2 * sum(z) > len(z)
PRED = {
    'maj5':    (5, lambda z: maj(z)),
    'maj3':    (3, lambda z: maj(z)),
    'xorand':  (5, lambda z: bool(z[0] ^ z[1] ^ z[2] ^ (z[3] & z[4]))),
    'xor3':    (3, lambda z: bool(z[0] ^ z[1] ^ z[2])),
    'majxor33': (9, lambda z: maj([z[0]^z[1]^z[2], z[3]^z[4]^z[5], z[6]^z[7]^z[8]])),
    'majxor52': (10, lambda z: maj([z[2*i]^z[2*i+1] for i in range(5)])),
}

def random_csp(pred, n, m, rng, y=None):
    """F = list of (scope, satset). Uniform injective scopes, uniform y."""
    k, P = PRED[pred]; F = []
    for j in range(m):
        S = tuple(rng.sample(range(n), k)); yj = rng.random() < 0.5 if y is None else y[j]
        sat = [a for a in itertools.product((0, 1), repeat=k) if P(a) == yj]
        F.append((S, sat))
    return F

def ext_majxor(n, m, rng, r=3):
    """Learner's extended CSP for MAJ5∘XOR_r: x (n vars) + block parities b (5m vars)."""
    F = []
    for j in range(m):
        S = rng.sample(range(n), 5 * r); yj = rng.random() < 0.5
        bvars = tuple(n + 5 * j + i for i in range(5))
        F.append((bvars, [a for a in itertools.product((0, 1), repeat=5) if maj(a) == yj]))
        for i in range(5):
            sc = tuple(S[r * i: r * i + r]) + (bvars[i],)
            F.append((sc, [a for a in itertools.product((0, 1), repeat=r + 1) if sum(a) % 2 == 0]))
    return F, n + 5 * m

def csp_sat(F, nv):
    s = Solver(name='cadical153')
    for S, sat in F:
        ss = set(sat)
        for a in itertools.product((0, 1), repeat=len(S)):
            if a not in ss: s.add_clause([-(v + 1) if a[i] else (v + 1) for i, v in enumerate(S)])
    r = s.solve(); s.delete(); return r

def gadget(F, nv):
    ports = {}
    def P(key):
        if key not in ports: ports[key] = len(ports)
        return ports[key]
    occ = [[] for _ in range(nv)]
    for j, (S, _) in enumerate(F):
        for v in S: occ[v].append(j)
    lessons, kind = [], []
    for v in range(nv):
        for b in (0, 1):
            lessons.append(tuple(sorted([P(('X', v))] + [P(('q', v, j, b)) for j in occ[v]]))); kind.append(('V', v, b))
    for j, (S, sat) in enumerate(F):
        P(('C', j))
        for a in sat:
            lessons.append(tuple(sorted([P(('C', j))] + [P(('q', v, j, 1 - a[i])) for i, v in enumerate(S)]))); kind.append(('C', j, a))
    return len(ports), lessons, kind, ports

def three_uniform(N, C, owner):
    """Pad every lesson to size = 0 mod 3 with shared pad ports (same pad set for lessons with the same
    'owner' port, i.e. the min port: X_v for Var lessons, C_j for Con lessons), then replace each lesson
    of size 3t by a rigid gadget on a connected cubic multigraph with 2t vertices.
    on-lessons {p_e, r_(e,u), r_(e,w)}, off-lessons {r_(e,u): e ∋ u}. Internal ports have degree 2."""
    nxt = [N]
    def new():
        nxt[0] += 1; return nxt[0] - 1
    # owner = the port of the lesson with the smallest index among ports common to its group: we pad per
    # (frozenset of 'own' ports) -- here simply: lessons sharing their minimum port get the same pads
    pads = {}; C2 = []
    for L in C:
        t = (-len(L)) % 3
        key = (owner[len(C2)], t)
        if key not in pads: pads[key] = [new() for _ in range(t)]
        C2.append(tuple(L) + tuple(pads[key]))
    out = []; tag = []
    for li, L in enumerate(C2):
        s = len(L); t = s // 3; V = 2 * t
        if t == 1: edges = [(0, 1)] * 3
        else: edges = [(i, (i + 1) % V) for i in range(V)] + [(i, i + t) for i in range(t)]
        r = {}
        for e, (u, w) in enumerate(edges): r[(e, u)] = new(); r[(e, w)] = new()
        for e, (u, w) in enumerate(edges): out.append((L[e], r[(e, u)], r[(e, w)])); tag.append((li, 1))
        for u in range(V): out.append(tuple(r[(e, uu)] for e, (a, b) in enumerate(edges) for uu in (a, b) if uu == u)); tag.append((li, 0))
    return nxt[0], out, tag, C2

def has_exact_cover(N, C):
    inc = [[] for _ in range(N)]
    for j, L in enumerate(C):
        for p in L: inc[p].append(j + 1)
    s = Solver(name='cadical153')
    for p in range(N):
        s.add_clause(inc[p])
        for a, b in itertools.combinations(inc[p], 2): s.add_clause([-a, -b])
    r = s.solve(); s.delete(); return r

def gf_solv_fast(N, C, q):
    """Ax = 1 over GF(q) (q prime), vectorised; same semantics as natpair.gf_solvable."""
    M = np.zeros((N, len(C) + 1), dtype=np.int64)
    for j, L in enumerate(C):
        for p in L: M[p, j] += 1
    M[:, -1] = 1; M %= q; r = 0; cols = len(C)
    for c in range(cols):
        nz = np.nonzero(M[r:, c])[0]
        if len(nz) == 0: continue
        piv = r + nz[0]; M[[r, piv]] = M[[piv, r]]
        M[r] = (M[r] * pow(int(M[r, c]), q - 2, q)) % q
        f = M[:, c].copy(); f[r] = 0; rows = np.nonzero(f)[0]
        if len(rows): M[rows] = (M[rows] - np.outer(f[rows], M[r])) % q
        r += 1
        if r == N: break
    return not np.any(np.all(M[:, :cols] == 0, axis=1) & (M[:, -1] != 0))

def half_weight_cg(N, C, seeds=(), tol=1e-7, maxit=400):
    """1/2·1 ∈ conv{1_{∪P} : P packing}? Column generation; pricing = max-weight packing (MILP)."""
    nl = len(C)
    Amat = np.zeros((N, nl))
    for j, L in enumerate(C):
        for p in L: Amat[p, j] = 1
    def u_of(P):
        u = np.zeros(N)
        for j in P: u[list(C[j])] = 1
        return u
    cols = [np.zeros(N)] + [u_of([j]) for j in range(nl)] + [u_of(P) for P in seeds]
    for it in range(maxit):
        U = np.array(cols).T; K = U.shape[1]
        c = np.r_[np.zeros(K), np.ones(2 * N)]
        Aeq = np.vstack([np.hstack([U, np.eye(N), -np.eye(N)]), np.r_[np.ones(K), np.zeros(2 * N)]])
        beq = np.r_[0.5 * np.ones(N), 1.0]
        res = linprog(c, A_eq=Aeq, b_eq=beq, bounds=(0, None), method='highs')
        if res.fun < tol: return True, it
        y = res.eqlin.marginals; yp, y0 = y[:N], y[N]
        w = Amat.T @ yp
        mres = milp(-w, constraints=LinearConstraint(Amat, -np.inf, 1), integrality=np.ones(nl), bounds=Bounds(0, 1))
        best = -mres.fun
        if best + y0 <= tol: return False, it
        P = [j for j in range(nl) if mres.x[j] > 0.5]; cols.append(u_of(P))
    return None, maxit

def blp(F, nv):
    """Basic LP of F: theta_v ∈ Δ{0,1}, nu_j ∈ Δ(sat_j), marginals consistent."""
    idx = {}; 
    def I(k):
        if k not in idx: idx[k] = len(idx)
        return idx[k]
    rows = []
    for v in range(nv): rows.append(({I(('t', v, 0)): 1, I(('t', v, 1)): 1}, 1))
    for j, (S, sat) in enumerate(F):
        rows.append(({I(('n', j, a)): 1 for a in sat}, 1))
        for i, v in enumerate(S):
            for b in (0, 1):
                d = {I(('n', j, a)): 1 for a in sat if a[i] == b}; d[I(('t', v, b))] = d.get(I(('t', v, b)), 0) - 1
                rows.append((d, 0))
    A = np.zeros((len(rows), len(idx))); b = np.zeros(len(rows))
    for r, (d, rhs) in enumerate(rows):
        for k, val in d.items(): A[r, k] += val
        b[r] = rhs
    return linprog(np.zeros(len(idx)), A_eq=A, b_eq=b, bounds=(0, None), method='highs').status == 0

def owners(kind, ports):
    return [ports[('X', k[1])] if k[0] == 'V' else ports[('C', k[1])] for k in kind]

def all_var_con_seeds(kind):
    """Two packings: all Var[v,0]; and one Con per constraint (first sat a)."""
    P1 = [i for i, k in enumerate(kind) if k[0] == 'V' and k[2] == 0]
    seen = set(); P2 = []
    for i, k in enumerate(kind):
        if k[0] == 'C' and k[1] not in seen: seen.add(k[1]); P2.append(i)
    return [P1, P2]

def blp_solution(F, nv):
    idx = {}
    def I(k):
        if k not in idx: idx[k] = len(idx)
        return idx[k]
    rows = []
    for v in range(nv): rows.append(({I(('t', v, 0)): 1, I(('t', v, 1)): 1}, 1))
    for j, (S, sat) in enumerate(F):
        rows.append(({I(('n', j, a)): 1 for a in sat}, 1))
        for i, v in enumerate(S):
            for b in (0, 1):
                d = {I(('n', j, a)): 1 for a in sat if a[i] == b}; d[I(('t', v, b))] = d.get(I(('t', v, b)), 0) - 1
                rows.append((d, 0))
    A = np.zeros((len(rows), len(idx))); bb = np.zeros(len(rows))
    for r, (d, rhs) in enumerate(rows):
        for k, val in d.items(): A[r, k] += val
        bb[r] = rhs
    res = linprog(np.zeros(len(idx)), A_eq=A, b_eq=bb, bounds=(0, None), method='highs')
    if res.status != 0: return None
    return {k: res.x[i] for k, i in idx.items()}

def hw_certificate(F, nv, N, C, kind):
    """From a BLP solution, the explicit decomposition 1/2·1 = 1/2·E[allVar(theta)] + 1/2·E[allCon(nu)],
    each expectation written as a finite convex combination by a common uniform u (inverse CDF).
    Returns (max coverage error, number of packings, all are packings)."""
    sol = blp_solution(F, nv)
    if sol is None: return None
    li = {k: i for i, k in enumerate(kind)}
    # allVar: Var[v,1] iff u < theta_v(1)
    bps = sorted(set([0.0, 1.0] + [min(max(sol[('t', v, 1)], 0), 1) for v in range(nv)]))
    combos = []
    for lo, hi in zip(bps, bps[1:]):
        if hi - lo < 1e-12: continue
        u = (lo + hi) / 2
        combos.append(((hi - lo) / 2, [li[('V', v, 1 if u < sol[('t', v, 1)] else 0)] for v in range(nv)]))
    # allCon: for each j, a = inverse CDF of nu_j at u
    cdfs = []; bps = {0.0, 1.0}
    for j, (S, sat) in enumerate(F):
        acc = 0.0; cd = []
        for a in sat:
            acc += max(sol[('n', j, a)], 0); cd.append((acc, a)); bps.add(min(acc, 1.0))
        cdfs.append(cd)
    bps = sorted(bps)
    for lo, hi in zip(bps, bps[1:]):
        if hi - lo < 1e-12: continue
        u = (lo + hi) / 2; P = []
        for j, cd in enumerate(cdfs):
            a = next((a for acc, a in cd if u < acc), cd[-1][1]); P.append(li[('C', j, a)])
        combos.append(((hi - lo) / 2, P))
    cov = np.zeros(N); ispack = True
    for w, P in combos:
        used = set()
        for L in P:
            if used & set(C[L]): ispack = False
            used |= set(C[L])
        cov[list(used)] += w
    return float(np.max(np.abs(cov - 0.5))), len(combos), ispack, sum(w for w, _ in combos)
