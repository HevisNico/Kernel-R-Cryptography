"""Single guarded cell (kernel-R closure.py law restricted to one cell, one port per external line):
gains g_p in {0..C}; lesson T (3-set of ports) pulses its ports; the cell fires iff sum_{p in T} g_p >= t
(closure.py: s >= theta with theta = t - 1/2); a silent pulsed cell adds one whole dose to every pulsed port
below the cap C; a firing cell writes nothing (stop on success).
Lived history = random curriculum (k = c*n distinct random 3-sets), one pass in a random order.

t=1, C=1: a lesson writes iff all ports are 0 -> greedy packing; inverse = exact cover of W (greedy.py).
t=2, C=2: a lesson writes iff sum <= 1 (then all 3 ports are <= 1, so the cap never clips: whole +1 doses).
  Each lesson writes at most once ever (after writing its sum is >= 3). Final g_p = #written lessons containing p.
  Inverse: find S subset L with  sum_{T in S, p in T} 1 = g_p  for every p, and an order of S in which every
  T in S has at most one earlier-written incidence on its ports.  Ports with g_p = 2 are edges between their two
  writers; the order condition (acyclic orientation with in-degree <= 1) holds iff this overlap multigraph on S is
  a forest.  Encoding: exact-count constraints (CaDiCaL), pairs sharing >= 2 ports forbidden, longer cycles cut
  lazily (CEGAR on the same incremental solver; conflicts accumulate over all rounds).
Every found history is turned into an explicit order (BFS of the forest, then the non-written lessons) and
re-simulated from zero; it must reproduce the public final state exactly."""
import random, time
from threading import Timer
from collections import defaultdict, deque
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def curriculum(n, k, rng):
    L = set()
    while len(L) < k:
        L.add(tuple(sorted(rng.sample(range(n), 3))))
    L = sorted(L); rng.shuffle(L); return L

def simulate(n, order, t, C):
    g = [0]*n; wrote = []
    for T in order:
        if sum(g[p] for p in T) < t:
            w = False
            for p in T:
                if g[p] < C: g[p] += 1; w = True
            if w: wrote.append(T)
    return g, wrote

def instance(n, c, t, C, rng):
    L = curriculum(n, int(round(c*n)), rng)
    g, wrote = simulate(n, L, t, C)    # L is in the random lived order
    # publish the curriculum in canonical (sorted) order: the lived order must not leak through variable indices
    return sorted(L), g, wrote

def _run(s, budget_left, deadline):
    s.conf_budget(max(1, budget_left))
    tl = deadline - time.time()
    if tl <= 0: return None
    tm = Timer(tl, lambda: s.interrupt()); tm.start()
    r = s.solve_limited(expect_interrupt=True); tm.cancel()
    return r

def solve_t1(n, L, g, budget, tlim):
    W = [p for p in range(n) if g[p] == 1]; Ws = set(W)
    inside = [T for T in L if set(T) <= Ws]
    inc = defaultdict(list)
    for j, T in enumerate(inside):
        for p in T: inc[p].append(j+1)
    s = Cadical153()
    pool = IDPool(start_from=len(inside)+1)
    for p in W:
        for cl in CardEnc.equals(inc[p], 1, vpool=pool, encoding=EncType.pairwise).clauses: s.add_clause(cl)
    t0 = time.time(); r = _run(s, budget, t0+tlim); dt = time.time()-t0
    conf = s.accum_stats().get('conflicts', 0)
    S = None
    if r:
        m = set(l for l in s.get_model() if l > 0); S = [inside[j] for j in range(len(inside)) if j+1 in m]
    s.delete()
    ok = None
    if S is not None:
        rest = [T for T in L if T not in set(S)]
        g2, _ = simulate(n, S + rest, 1, 1); ok = (g2 == g)
    return dict(res=r, conflicts=conf, time=round(dt, 2), rounds=1, cands=len(inside), verified=ok)

def forest_order(S):
    """Return (order, cycle) : BFS order if the port-overlap multigraph of S is a forest, else one cycle (lesson list)."""
    byp = defaultdict(list)
    for j, T in enumerate(S):
        for p in T: byp[p].append(j)
    adj = defaultdict(list)
    for p, js in byp.items():
        if len(js) == 2: a, b = js; adj[a].append((b, p)); adj[b].append((a, p))
    seen = {}; order = []; cycles = []
    for r0 in range(len(S)):
        if r0 in seen: continue
        seen[r0] = (None, None); dq = deque([r0]); depth = {r0: 0}
        while dq:
            u = dq.popleft(); order.append(u)
            for v, p in adj[u]:
                if seen[u][1] == p: continue  # the edge we came in by
                if v in seen:
                    if depth[v] >= depth[u] or True:
                        # cycle: walk both up to LCA
                        a, b = u, v; pa, pb = [a], [b]
                        while a != b:
                            if depth[a] >= depth[b]: a = seen[a][0]; pa.append(a)
                            else: b = seen[b][0]; pb.append(b)
                        cyc = pa[:-1] + pb[::-1]
                        cycles.append(cyc)
                    continue
                seen[v] = (u, p); depth[v] = depth[u]+1; dq.append(v)
    return order, cycles

def solve_t2(n, L, g, budget, tlim, max_rounds=100000):
    cand = [T for T in L if all(g[p] >= 1 for p in T)]
    inc = defaultdict(list)
    for j, T in enumerate(cand):
        for p in T: inc[p].append(j+1)
    s = Cadical153(); pool = IDPool(start_from=len(cand)+1)
    for p in range(n):
        if g[p] == 0: continue
        lits = inc[p]
        if len(lits) < g[p]: return dict(res=False, conflicts=0, time=0, rounds=0, cands=len(cand), verified=None)
        for cl in CardEnc.equals(lits, g[p], vpool=pool, encoding=EncType.seqcounter).clauses: s.add_clause(cl)
    npair = 0
    for a in range(len(cand)):
        for b in range(a+1, len(cand)):
            if len(set(cand[a]) & set(cand[b])) >= 2: s.add_clause([-(a+1), -(b+1)]); npair += 1
    t0 = time.time(); deadline = t0+tlim; rounds = 0; r = None; S = None; ncut = 0
    while rounds < max_rounds:
        rounds += 1
        used = s.accum_stats().get('conflicts', 0)
        if used >= budget: r = None; break
        r = _run(s, budget-used, deadline)
        if not r: break
        m = set(l for l in s.get_model() if l > 0)
        idx = [j for j in range(len(cand)) if j+1 in m]; Sl = [cand[j] for j in idx]
        order, cycles = forest_order(Sl)
        if not cycles: S = [Sl[i] for i in order]; break
        for cyc in cycles:
            s.add_clause([-(idx[i]+1) for i in set(cyc)]); ncut += 1
        r = None
    dt = time.time()-t0; conf = s.accum_stats().get('conflicts', 0); s.delete()
    ok = None
    if S is not None:
        Ss = set(S); rest = [T for T in L if T not in Ss]
        g2, wrote = simulate(n, S + rest, 2, 2); ok = (g2 == g and set(wrote) == Ss)
    return dict(res=(True if S is not None else r), conflicts=conf, time=round(dt, 2), rounds=rounds, cuts=ncut,
                cands=len(cand), pairs2=npair, verified=ok)
