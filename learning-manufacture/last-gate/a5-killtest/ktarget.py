"""Target curriculum K_{P,W}: LawHub hub padding (cap 1, t = |H|+1) of the CSP-to-curriculum
gadget (CspGadget.lean), with BOTH constraint ports C j^0, C j^1 so that the state chooses b.

Ports: hubs H (t-1 of them), X v, C j c (c in {0,1}), q j i beta (constraint j, position i, bit beta).
Lessons (all padded with H):
  Var v beta = {X v} u {q j i beta : W[j][i] = v}
  Con j a    = {C j P(a)} u {q j i (1 - a_i) : i < k}       for every a in {0,1}^k
Input state s_b = H u {X v} u {all q} u {C j b_j}.  Slice weight w = |H| + n + m + 2 k m.
Lived(s_b)  <=>  exact cover of s_b \\ H  <=>  b in range(x -> (P(x_{W j}))_j).
"""
import numpy as np, itertools, random

PA = 0x18fb3ab   # 3-forcing, degree 3, |W1| = 8 on every input (least max correlation)
PB = 0x18bf1bb   # 3-forcing, least total degree-1 Walsh weight (288/1024)
MAJ5 = sum(1 << x for x in range(32) if bin(x).count('1') >= 3)
K = 5


def pval(P, a):  # a: tuple of bits, a[i] is input i
    x = sum(b << i for i, b in enumerate(a))
    return (P >> x) & 1


def three_forcing(P, k=5):
    for A in itertools.combinations(range(k), 3):
        for b in (0, 1):
            ok = False
            for z in itertools.product((0, 1), repeat=3):
                if all(pval(P, a) == b for a in itertools.product((0, 1), repeat=k)
                       if all(a[A[t]] == z[t] for t in range(3))):
                    ok = True; break
            if not ok:
                return False
    return True


def random_wiring(n, m, k=5, rng=random):
    return [tuple(rng.sample(range(n), k)) for _ in range(m)]


def evalf(P, W, x):
    return [pval(P, tuple(x[v] for v in w)) for w in W]


class Gadget:
    def __init__(self, P, W, n, nh=1, k=5):
        self.P, self.W, self.n, self.m, self.k, self.nh = P, W, n, len(W), k, nh
        idx = {}
        def port(name):
            if name not in idx:
                idx[name] = len(idx)
            return idx[name]
        self.H = [port(('H', h)) for h in range(nh)]
        for v in range(n):
            port(('X', v))
        for j in range(self.m):
            for c in (0, 1):
                port(('C', j, c))
        for j in range(self.m):
            for i in range(k):
                for b in (0, 1):
                    port(('q', j, i, b))
        self.idx = idx
        self.names = {v: kk for kk, v in idx.items()}
        les = []; lname = []
        for v in range(n):
            for b in (0, 1):
                L = {idx[('X', v)]} | {idx[('q', j, i, b)] for j in range(self.m) for i in range(k) if W[j][i] == v}
                les.append(frozenset(L)); lname.append(('Var', v, b))
        for j in range(self.m):
            for a in itertools.product((0, 1), repeat=k):
                L = {idx[('C', j, pval(P, a))]} | {idx[('q', j, i, 1 - a[i])] for i in range(k)}
                les.append(frozenset(L)); lname.append(('Con', j, a))
        self.les = les          # WITHOUT hubs (hubs added by the learner)
        self.lname = lname
        self.nports = len(idx)

    def state_b(self, b):
        s = set(self.H) | {self.idx[('X', v)] for v in range(self.n)}
        s |= {self.idx[('q', j, i, c)] for j in range(self.m) for i in range(self.k) for c in (0, 1)}
        s |= {self.idx[('C', j, b[j])] for j in range(self.m)}
        return frozenset(s)

    def weight(self):
        return self.nh + self.n + self.m + 2 * self.k * self.m


# ---------------- literal learner (OrderDegeneracy.Passes / write, cap C, threshold t) -------------
def literal_run(lessons_with_hubs, order, t, C=1, nports=None):
    g = [0] * nports
    writers = []
    for li in order:
        T = lessons_with_hubs[li]
        load = sum(g[p] for p in T)
        if load < t and any(g[p] < C for p in T):
            for p in T:
                g[p] = min(C, g[p] + 1)
            writers.append(li)
    return tuple(g), writers


# ---------------- exact cover of s \ H by lessons inside s ---------------------------------------
def inside(G, s):
    return [li for li, L in enumerate(G.les) if L <= s]


def cover_cnf(G, s):
    """CNF: lesson variables (lessons inside s), each port of s\\H covered exactly once."""
    cand = inside(G, s)
    var = {li: i + 1 for i, li in enumerate(cand)}
    byport = {}
    for li in cand:
        for p in G.les[li]:
            byport.setdefault(p, []).append(var[li])
    cls = []
    H = set(G.H)
    for p in s:
        if p in H:
            continue
        lst = byport.get(p, [])
        cls.append(lst[:])               # at least one (empty clause if none)
        for a, b in itertools.combinations(lst, 2):
            cls.append([-a, -b])
    return cls, var, cand


def csp_cnf(P, W, b, n, k=5):
    cls = []
    for j, w in enumerate(W):
        for a in itertools.product((0, 1), repeat=k):
            if pval(P, a) != b[j]:
                cls.append([-(w[i] + 1) if a[i] else (w[i] + 1) for i in range(k)])
    return cls
