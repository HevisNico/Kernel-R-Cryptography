# Strong cliques at the boundary of the dichotomy (one guarded cell, threshold 1, cap 1).
# A lesson writes iff all its ports are still 0 (HardHalf.oneCell_step).  Run: python3 -I check_strong_clique.py
#  (A) finals = unions of maximal packings (= maximal independent sets of the competition graph);
#      port v has the same value in every final  <=>  no lesson contains v, or C_v is strong;
#      single final  <=>  C_v strong for every covered port  <=>  every maximal packing covers every covered port.
#  (B) <= 2 ports per lesson: per-port decision by max-weight matching agrees with brute force.
#  (C) <= 3 ports: v fixed in H + {{v,u} : u in U}  <=>  H has no exact cover of U (FIXED-PORT coNP-hard).
#  (D) unbounded lessons: the Tao-Yang-Zang (2026) CIS graph of a 3-SAT instance, turned into a curriculum
#      with polynomially many ports (the clause clique + one maximal clique per edge):
#      single final  <=>  graph is CIS  <=>  formula UNSAT.
#  (E) census for the open 3-port case.
import itertools, random, sys
import networkx as nx

random.seed(20261209)

def finals_all_orders(K):
    out = set()
    for perm in itertools.permutations(range(len(K))):
        w = set()
        for i in perm:
            if not (K[i] & w):
                w |= K[i]
        out.add(frozenset(w))
    return out

def max_packings(K):
    # index sets of pairwise-disjoint lessons meeting every lesson (lessons nonempty)
    res = []
    m = len(K)
    def rec(i, used, chosen):
        if i == m:
            if all(K[j] & used for j in range(m)):
                res.append(tuple(chosen))
            return
        rec(i + 1, used, chosen)
        if not (K[i] & used):
            chosen.append(i); rec(i + 1, used | K[i], chosen); chosen.pop()
    rec(0, frozenset(), [])
    return res

def union(K, idx):
    return frozenset().union(*[K[i] for i in idx]) if idx else frozenset()

def strong(K, mps, v):
    return all(any(v in K[i] for i in P) for P in mps)

def missable_packing(K, v):
    withv = [L for L in K if v in L]
    avoid = [L for L in K if v not in L]
    def rec(i, used):
        if all(L & used for L in withv):
            return True
        if i == len(avoid):
            return False
        if rec(i + 1, used):
            return True
        return (not (avoid[i] & used)) and rec(i + 1, used | avoid[i])
    return bool(withv) and rec(0, frozenset())

def rand_curr(n, m, kmax):
    return [frozenset(random.sample(range(n), random.randint(1, min(kmax, n)))) for _ in range(m)]

# ---------------- (A)
cnt = dict(curricula=0, ports=0, pred=0, determined_uncovered=0, compete_pred=0, dup=0)
for t in range(4000):
    n = random.randint(2, 7); m = random.randint(1, 7)
    K = rand_curr(n, m, 3 if t % 2 else 4)
    if len(set(K)) < len(K): cnt['dup'] += 1
    F = finals_all_orders(K)
    mps = max_packings(K)
    assert F == {union(K, P) for P in mps}, K
    cover = frozenset().union(*K)
    for v in range(n + 1):  # n is a port in no lesson
        det = len({v in w for w in F}) == 1
        Cv_empty = all(v not in L for L in K)
        assert det == (Cv_empty or strong(K, mps, v))
        assert all(v in w for w in F) == strong(K, mps, v)
        assert (not Cv_empty and not strong(K, mps, v)) == missable_packing(K, v)
        cnt['ports'] += 1
        if Cv_empty: cnt['determined_uncovered'] += 1
    pred = len(F) == 1
    assert pred == all(strong(K, mps, v) for v in cover)
    assert pred == all(union(K, P) == cover for P in mps)
    cnt['curricula'] += 1
    if pred:
        cnt['pred'] += 1
        if any(K[i] & K[j] for i in range(m) for j in range(i + 1, m)): cnt['compete_pred'] += 1
print("(A) curricula %(curricula)d (with duplicate lessons %(dup)d), ports %(ports)d, of which uncovered %(determined_uncovered)d;"
      " predictable %(pred)d, of which with competition %(compete_pred)d -- all assertions pass" % cnt)

# ---------------- (B)
def missable_matching(K, v):
    withv = [L for L in K if v in L]
    if not withv or frozenset([v]) in K:
        return False
    S = set().union(*withv) - {v}
    G = nx.Graph()
    for L in K:
        if v in L: continue
        l = sorted(L)
        if len(l) == 2: G.add_edge(l[0], l[1], weight=(l[0] in S) + (l[1] in S))
        else: G.add_edge(l[0], ('pendant', l[0]), weight=int(l[0] in S))
    M = nx.max_weight_matching(G)
    covered = sum(G[a][b]['weight'] for a, b in M)
    return covered == len(S)

nb = 0
for t in range(4000):
    n = random.randint(2, 8); m = random.randint(1, 9)
    K = rand_curr(n, m, 2)
    for v in range(n):
        assert missable_matching(K, v) == missable_packing(K, v), (K, v)
        nb += 1
print("(B) 2-port per-port decider (max-weight matching) agrees with brute force on %d ports" % nb)

# ---------------- (C)
def has_exact_cover(H, U):
    H = list(set(H))
    def rec(rem):
        if not rem: return True
        x = min(rem)
        return any(rec(rem - T) for T in H if x in T and T <= rem)
    return rec(frozenset(U))

nc = [0, 0]
for t in range(600):
    q = random.choice([2, 3]); U = list(range(3 * q)); v = 99
    H = [frozenset(random.sample(U, 3)) for _ in range(random.randint(1, 7 if q == 2 else 6))]
    K = H + [frozenset([v, u]) for u in U]
    mps = max_packings(K)
    fixed = strong(K, mps, v)
    if len(K) <= 9:
        assert fixed == all(v in w for w in finals_all_orders(K))
    ec = has_exact_cover(H, U)
    assert fixed == (not ec)
    nc[ec] += 1
print("(C) X3C gadget: v fixed <=> no exact cover, %d instances (%d with a cover)" % (sum(nc), nc[1]))

# ---------------- (D)
def sat(n, clauses):
    for a in itertools.product([False, True], repeat=n):
        if all(any(a[abs(l) - 1] == (l > 0) for l in c) for c in clauses): return True
    return False

def tyz_graph(n, clauses):
    G = nx.Graph()
    lit = lambda l: ('x', l)          # literal vertex, l = +i / -i
    for i in range(1, n + 1): G.add_edge(lit(i), lit(-i))
    H = []
    for j, c in enumerate(clauses):
        Hj = [('c', j)]
        G.add_node(('c', j))
        vars_c = {abs(l) for l in c}
        Z = [k for k in range(1, n + 1) if k not in vars_c]
        for k in Z:
            G.add_edge(('h', j, k), ('h', j, -k))     # u^j_k  -  ubar^j_k
            Hj += [('h', j, k), ('h', j, -k)]
        H.append(Hj)
        for l in c:                                   # literal in clause: adjacent to all of H_j
            for y in Hj: G.add_edge(lit(l), y)
        for k in Z:                                   # sigma adjacent to sigma^j only
            G.add_edge(lit(k), ('h', j, k)); G.add_edge(lit(-k), ('h', j, -k))
    for a in range(len(H)):
        for b in range(a + 1, len(H)):
            for y in H[a]:
                for z in H[b]: G.add_edge(y, z)
    return G

def maximal_stable_sets(G):
    return [frozenset(s) for s in nx.find_cliques(nx.complement(G))]

def ok_instance(n, clauses):
    lits = [l for c in clauses for l in c]
    if any(len({abs(l) for l in c}) < 3 for c in clauses): return False
    if any(l not in lits for i in range(1, n + 1) for l in (i, -i)): return False
    if any(all(l in c for c in clauses) for l in lits): return False
    return True

nd = [0, 0]; maxdeg = 0; maxports = 0; tried = 0
while sum(nd) < 120 and tried < 200000:
    tried += 1
    n = random.choice([4, 4, 5]); m = random.randint(6, 13) if n == 4 else random.randint(8, 11)
    clauses = [tuple(random.choice([1, -1]) * x for x in random.sample(range(1, n + 1), 3)) for _ in range(m)]
    if not ok_instance(n, clauses): continue
    s = sat(n, clauses)
    if not s and nd[0] >= 60: continue
    if s and nd[1] >= 60: continue
    G = tyz_graph(n, clauses)
    MIS = maximal_stable_sets(G)
    cliques = [frozenset(c) for c in nx.find_cliques(G)]
    cis = all(C & S for C in cliques for S in MIS)
    assert cis == (not s)
    # curriculum: ports = clause clique + one maximal clique per edge (greedy extension)
    order = sorted(G.nodes, key=str)
    ports = {frozenset(('c', j) for j in range(m))}
    for a, b in G.edges:
        C = {a, b}
        for x in order:
            if x not in C and all(G.has_edge(x, y) for y in C): C.add(x)
        ports.add(frozenset(C))
    ports = list(ports)
    lesson = {x: frozenset(i for i, C in enumerate(ports) if x in C) for x in G.nodes}
    # competition graph of the curriculum is G
    for x, y in itertools.combinations(G.nodes, 2):
        assert bool(lesson[x] & lesson[y]) == G.has_edge(x, y)
    # finals = unions over maximal stable sets (A); single final <=> every port clique meets every MIS
    finals = {frozenset().union(*[lesson[x] for x in S]) for S in MIS}
    pred = len(finals) == 1
    assert pred == all(C & S for C in ports for S in MIS)
    assert pred == (not s)
    maxports = max(maxports, max(len(L) for L in lesson.values()))
    nd[s] += 1
print("(D) TYZ curriculum: single final <=> CIS <=> UNSAT on %d 3-SAT instances (n = 4, 5; %d SAT, %d UNSAT);"
      " largest lesson %d ports" % (sum(nd), nd[1], nd[0], maxports))

# ---------------- (E) census, 3-port lessons: how large must a missability witness be?
def min_witness(K, v):
    withv = [L for L in K if v in L]
    avoid = [L for L in K if v not in L]
    best = [None]
    def rec(i, used, k):
        if best[0] is not None and k >= best[0]: return
        if all(L & used for L in withv):
            best[0] = k; return
        if i == len(avoid): return
        if not (avoid[i] & used): rec(i + 1, used | avoid[i], k + 1)
        rec(i + 1, used, k)
    rec(0, frozenset(), 0)
    return best[0]

hist = {}; npred = 0; ntot = 0
for t in range(3000):
    n = random.randint(4, 9); m = random.randint(3, 9)
    K = [frozenset(random.sample(range(n), random.choice([2, 3, 3]))) for _ in range(m)]
    ntot += 1
    ws = [min_witness(K, v) for v in frozenset().union(*K)]
    ws = [w for w in ws if w is not None]
    if not ws: npred += 1; continue
    w = min(ws); hist[w] = hist.get(w, 0) + 1
print("(E) 3-port census: %d curricula, %d predictable; smallest missability witness (lessons) histogram %s"
      % (ntot, npred, dict(sorted(hist.items()))))
print("all checks pass")
