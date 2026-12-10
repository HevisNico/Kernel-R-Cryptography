"""A5 target (collaborator I): group tables, hypergraphs, LawHub gadget E_A5 (G's encoding, with c_j),
literal learner, exact-cover search, CSP encodings."""
import itertools, random
import numpy as np

# ---------- group A5 as even permutations of 5 points; (a*b)(i) = a(b(i)) ----------
def _perms():
    P = [p for p in itertools.permutations(range(5))
         if sum(1 for i in range(5) for j in range(i + 1, 5) if p[i] > p[j]) % 2 == 0]
    return P
PERMS = _perms(); G = len(PERMS); IDX = {p: i for i, p in enumerate(PERMS)}
MUL = np.array([[IDX[tuple(a[b[i]] for i in range(5))] for b in PERMS] for a in PERMS], dtype=np.int16)
ONE = IDX[tuple(range(5))]
INV = np.array([int(np.where(MUL[i] == ONE)[0][0]) for i in range(G)], dtype=np.int16)
assert G == 60

def prod3(a, b, c):
    return int(MUL[MUL[a, b], c])

def solve3(pos, known, b):
    """value of the variable at position pos (0,1,2) given the two others (known = tuple of the other two, in order)
    such that x0 x1 x2 = b."""
    if pos == 2:
        a, c = known; return int(MUL[INV[MUL[a, c]], b])          # z = (ac)^-1 b
    if pos == 0:
        y, z = known; return int(MUL[b, INV[MUL[y, z]]])          # x = b (yz)^-1
    x, z = known; return int(MUL[MUL[INV[x], b], INV[z]])        # y = x^-1 b z^-1

# ---------- hypergraphs ----------
def regular(n, d, rng, simple=True):
    """random 3-uniform d-regular hypergraph by configuration model; rejects repeated vertices in an edge
    and (if simple) repeated edges."""
    while True:
        pts = [v for v in range(n) for _ in range(d)]; rng.shuffle(pts)
        E = [tuple(pts[3 * i:3 * i + 3]) for i in range(len(pts) // 3)]
        if not all(len(set(e)) == 3 for e in E): continue
        if simple and len(set(frozenset(e) for e in E)) < len(E): continue
        return E

def phi(W, x):
    return [prod3(x[u], x[v], x[w]) for (u, v, w) in W]

# ---------- the gadget ----------
class Gadget:
    """E_A5: ports hub, c_j, sigma_{j,b}, e_{v,j,h}; lessons Var(v,g), Con(j,a) (a in G^3).
    If restrict_b is given (the input cube D, one selector per constraint), only the Con lessons that fit the
    D-state (product = b_j) are generated; the others are blocked by sigma or by c_j anyway (proved in notes)."""
    def __init__(self, n, W, restrict_b=None, hubs=1):
        self.n, self.W, self.m = n, W, len(W)
        self.ports = {}
        def P(name):
            if name not in self.ports: self.ports[name] = len(self.ports)
            return self.ports[name]
        self.hub = [P(('hub', i)) for i in range(hubs)]
        self.occ = [[] for _ in range(n)]   # (j, r)
        for j, w in enumerate(W):
            for r, v in enumerate(w): self.occ[v].append((j, r))
        for j in range(self.m):
            P(('c', j))
            for bb in (range(G) if restrict_b is None else [restrict_b[j]]): P(('s', j, bb))
            for r in range(3):
                for h in range(G): P(('e', W[j][r], j, h))
        self.lessons, self.lname = [], []
        for v in range(n):
            for g in range(G):
                L = set(self.hub) | {self.ports[('e', v, j, h)] for (j, r) in self.occ[v] for h in range(G) if h != g}
                self.lessons.append(frozenset(L)); self.lname.append(('Var', v, g))
        for j in range(self.m):
            u, v, w = W[j]
            if restrict_b is None:
                triples = itertools.product(range(G), repeat=3)
            else:
                triples = ((a, c, solve3(2, (a, c), restrict_b[j])) for a in range(G) for c in range(G))
            for a in triples:
                L = set(self.hub) | {self.ports[('c', j)], self.ports[('s', j, prod3(*a))],
                                     self.ports[('e', u, j, a[0])], self.ports[('e', v, j, a[1])],
                                     self.ports[('e', w, j, a[2])]}
                self.lessons.append(frozenset(L)); self.lname.append(('Con', j, a))
        self.N = len(self.ports)

    def D_state(self, b):
        s = set(self.hub)
        for j in range(self.m):
            s.add(self.ports[('c', j)]); s.add(self.ports[('s', j, b[j])])
            for r in range(3):
                for h in range(G): s.add(self.ports[('e', self.W[j][r], j, h)])
        return frozenset(s)

    def cover_of(self, x):
        """the exact cover given by a solution x (lesson indices)"""
        idx = {nm: i for i, nm in enumerate(self.lname)}
        L = [idx[('Var', v, x[v])] for v in range(self.n)]
        L += [idx[('Con', j, tuple(x[t] for t in self.W[j]))] for j in range(self.m)]
        return L

# ---------- literal learner (LawHub: cap 1, t = hubs + 1; a lesson writes iff fewer than t of its ports are set) ----------
def learn(lessons, order, t, state=frozenset()):
    s = set(state); writers = []
    for i in order:
        L = lessons[i]
        if len(L & s) < t:
            s |= L; writers.append(i)
    return frozenset(s), writers

def blocked_all(lessons, s, t):
    return all(len(L & s) >= t for L in lessons)

# ---------- exact cover (Algorithm X with dict-of-sets), enumerate up to `limit` covers ----------
def exact_covers(universe, sets, limit=None):
    X = {p: set() for p in universe}
    Y = {}
    for i, S in enumerate(sets):
        if S <= universe:
            Y[i] = S
            for p in S: X[p].add(i)
    out = []
    def select(r):
        cols = []
        for j in Y[r]:
            for i in X[j]:
                for k in Y[i]:
                    if k != j: X[k].remove(i)
            cols.append(X.pop(j))
        return cols
    def deselect(r, cols):
        for j in reversed(list(Y[r])):
            X[j] = cols.pop()
            for i in X[j]:
                for k in Y[i]:
                    if k != j: X[k].add(i)
    sol = []
    def rec():
        if limit is not None and len(out) >= limit: return
        if not X:
            out.append(list(sol)); return
        c = min(X, key=lambda c: len(X[c]))
        for r in list(X[c]):
            sol.append(r); cols = select(r); rec(); deselect(r, cols); sol.pop()
            if limit is not None and len(out) >= limit: return
    rec()
    return out

# ---------- CSP encodings ----------
def csp_cnf(n, W, b, amo='seq'):
    """one-hot x_{v,g} (var id v*G+g+1), exactly-one per variable (seq counter AMO), and for every constraint the
    3*3600 support clauses x_p = a & x_q = c -> x_r = solve (all three directions)."""
    from pysat.card import CardEnc, EncType
    var = lambda v, g: v * G + g + 1
    cls = []; top = n * G
    for v in range(n):
        lits = [var(v, g) for g in range(G)]
        cls.append(lits)
        enc = CardEnc.atmost(lits, bound=1, top_id=top, encoding=EncType.seqcounter)
        cls += enc.clauses; top = max(top, enc.nv)
    for j, w in enumerate(W):
        for pos in range(3):
            o = [q for q in range(3) if q != pos]
            for a in range(G):
                for c in range(G):
                    z = solve3(pos, (a, c), b[j])
                    cls.append([-var(w[o[0]], a), -var(w[o[1]], c), var(w[pos], z)])
    return cls, top
