"""E3: engines separating lived (planted b) from pseudo-lived (random b, UNSAT) states s_b."""
import sys, random, itertools, json, time
sys.path.insert(0, '.')
from ktarget import *
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
from pysat.solvers import Cadical153
import networkx as nx
from networkx.algorithms.approximation import treewidth_min_fill_in

P = int(sys.argv[1], 16)
tag = sys.argv[2]
sizes = [int(v) for v in sys.argv[3].split(',')]
D = float(sys.argv[4])
NT = int(sys.argv[5]) if len(sys.argv) > 5 else 10
out = open('logs/e3_%s.jsonl' % tag, 'w')
random.seed(hash(tag) & 0xffff)

def lp_feasible(G, s):
    cand = inside(G, s); H = set(G.H)
    ports = [p for p in s if p not in H]; row = {p: r for r, p in enumerate(ports)}
    A = lil_matrix((len(ports), len(cand)))
    for c, li in enumerate(cand):
        for p in G.les[li]: A[row[p], c] = 1
    res = linprog(np.zeros(len(cand)), A_eq=A.tocsr(), b_eq=np.ones(len(ports)), bounds=(0, 1), method='highs')
    return res.status == 0

def gf2_solvable(G, s):
    cand = inside(G, s); H = set(G.H)
    ports = [p for p in s if p not in H]; nc = len(cand)
    rows = []
    for p in ports:
        r = 0
        for c, li in enumerate(cand):
            if p in G.les[li]: r |= 1 << c
        rows.append(r | (1 << nc))   # augmented bit at position nc
    piv = {}
    for r in rows:
        for c in range(nc):
            if not (r >> c & 1): continue
            if c in piv: r ^= piv[c]
            else: piv[c] = r; break
        else:
            if r >> nc & 1: return False
    # re-check rows that were reduced to only augmented bit (handled above when loop exhausts)
    return True

def gf2_solvable2(G, s):
    # straightforward elimination with full reduction
    cand = inside(G, s); H = set(G.H)
    ports = [p for p in s if p not in H]; nc = len(cand)
    basis = []  # list of (pivotbit, row)
    for p in ports:
        r = 1 << nc
        for c, li in enumerate(cand):
            if p in G.les[li]: r |= 1 << c
        for pb, br in basis:
            if r >> pb & 1: r ^= br
        low = r & ((1 << nc) - 1)
        if low == 0:
            if r: return False
            continue
        pb = low.bit_length() - 1
        basis.append((pb, r))
    return True

def unit_prop(G, s):
    cls, var, cand = cover_cnf(G, s)
    if any(len(c) == 0 for c in cls): return False
    with Cadical153(bootstrap_with=cls) as S:
        st, lits = S.propagate(assumptions=[])
        return st

def cdcl(cls):
    with Cadical153(bootstrap_with=cls) as S:
        r = S.solve(); st = S.accum_stats()
        return r, st.get('conflicts', None)

def tw(W, n):
    Gr = nx.Graph(); Gr.add_nodes_from(range(n))
    for w in W:
        for a, c in itertools.combinations(w, 2): Gr.add_edge(a, c)
    return treewidth_min_fill_in(Gr)[0]

def mus_size(P, W, b, n, budget=600):
    """deletion-based MUS over constraints (minimal, not minimum)."""
    m = len(W)
    groups = []
    for j, w in enumerate(W):
        groups.append(csp_cnf(P, [w], [b[j]], n))
    sel = [n + 1 + j for j in range(m)]
    S = Cadical153()
    for j in range(m):
        for c in groups[j]: S.add_clause(c + [-sel[j]])
    core = list(range(m)); t0 = time.time()
    if S.solve(assumptions=[sel[j] for j in core]): S.delete(); return None
    i = 0
    while i < len(core):
        if time.time() - t0 > budget: S.delete(); return ('timeout', len(core))
        trial = core[:i] + core[i + 1:]
        if not S.solve(assumptions=[sel[j] for j in trial]):
            cr = S.get_core(); cs = set(cr) if cr else set(sel[j] for j in trial)
            core = [j for j in trial if sel[j] in cs]
        else:
            i += 1
    S.delete(); return len(core)

# correlation-vote inverter (Bogdanov-Qiao style), then WalkSAT-like repair, then CDCL with phases
w1 = []
for i in range(5):
    c = sum((1 - 2 * pval(P, a)) * (1 - 2 * a[i]) for a in itertools.product((0, 1), repeat=5))
    w1.append(c)
def vote(P, W, b, n):
    sc = [0.0] * n
    for j, w in enumerate(W):
        for i, v in enumerate(w):
            # P(x) correlates with x_i with sign w1[i]: E[(-1)^{P}(-1)^{x_i}] = w1/32
            sc[v] += w1[i] * (1 - 2 * b[j])
    return [0 if s >= 0 else 1 for s in sc]  # (-1)^{x_v} ~ sign(sc)
def walk(P, W, b, n, x, steps):
    occ = [[] for _ in range(n)]
    for j, w in enumerate(W):
        for v in w: occ[v].append(j)
    x = x[:]
    bad = set(j for j, w in enumerate(W) if pval(P, tuple(x[v] for v in w)) != b[j])
    rnd = random.Random(1)
    for st in range(steps):
        if not bad: return x, st
        j = rnd.choice(tuple(bad)); w = W[j]
        if rnd.random() < 0.3:
            v = rnd.choice(w)
        else:
            best = None
            for v in w:
                x[v] ^= 1
                delta = sum(1 for jj in occ[v] if (pval(P, tuple(x[u] for u in W[jj])) != b[jj])) - \
                        sum(1 for jj in occ[v] if jj in bad)
                x[v] ^= 1
                if best is None or delta < best[0]: best = (delta, v)
            v = best[1]
        x[v] ^= 1
        for jj in occ[v]:
            if pval(P, tuple(x[u] for u in W[jj])) != b[jj]: bad.add(jj)
            else: bad.discard(jj)
    return None, steps

t0 = time.time()
for n in sizes:
    m = int(D * n)
    for trial in range(NT):
        W = random_wiring(n, m)
        x = [random.randint(0, 1) for _ in range(n)]
        bp = evalf(P, W, x)
        while True:
            br = [random.randint(0, 1) for _ in range(m)]
            r, conf_r = cdcl(csp_cnf(P, W, br, n))
            if not r: break
        rp, conf_p = cdcl(csp_cnf(P, W, bp, n))
        rec = dict(n=n, D=D, m=m, trial=trial, P=hex(P), conf_unsat_random=conf_r, conf_sat_planted=conf_p)
        xv = vote(P, W, bp, n)
        rec['vote_acc'] = sum(a == c for a, c in zip(xv, x)) / n
        sol, st = walk(P, W, bp, n, xv, 50 * n)
        rec['walk_planted_ok'] = sol is not None; rec['walk_steps'] = st
        if n <= 400:
            G = Gadget(P, W, n)
            sp, sr = G.state_b(bp), G.state_b(br)
            rec['lp_planted'] = lp_feasible(G, sp); rec['lp_random'] = lp_feasible(G, sr)
            rec['gf2_planted'] = gf2_solvable2(G, sp); rec['gf2_random'] = gf2_solvable2(G, sr)
            rec['up_planted'] = unit_prop(G, sp); rec['up_random'] = unit_prop(G, sr)
            rec['gadget_cdcl_random'] = cdcl(cover_cnf(G, sr)[0])[1] if n <= 64 else None
        if n <= 200:
            rec['tw_ub'] = tw(W, n)
        if n <= 48:
            rec['mus_random'] = mus_size(P, W, br, n, budget=300)
        out.write(json.dumps(rec) + '\n'); out.flush()
        if time.time() - t0 > 1450: sys.exit(0)
    print(tag, n, 'done', round(time.time() - t0), flush=True)
