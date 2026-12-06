"""Family of monotone capped single-cell laws (exp B and C).
Ports g_p in {0..C}. Lesson T (3-set) arrives: if sum_{p in T} g_p < t, add +1 to every port of T with g_p < C;
otherwise silent.  t = 1 (C = 1): full silence guard (guarded.py t=1).  t >= 3C: the guard never bites
(a lesson is silent only when all its ports are already saturated, which is a no-op anyway) -> exp B,
"write-unless-saturated": g_p = min(C, #lessons containing p), order-independent.
Intermediate t: exp C (guard + per-port saturation).

State is monotone, so (i) a non-writer can be moved to the end WLOG (it is silent there iff it was silent before),
(ii) g_p(time) = min(C, #earlier writers containing p).
Inverse: choose writer set S and an order with
  count: g_p < C -> #S-lessons on p == g_p ; g_p == C -> >= C ;
  forced: a lesson that is not a final no-op (final sum < t and not all ports at C) must be in S;
  guard: for T in S, sum_p min(C, #earlier S-lessons on p) <= t-1, and some p with #earlier < C.
Order: precedence literal per candidate pair sharing a port; same-port triangles eager, other cycles cut lazily (CEGAR).
Found history -> topological order of S, then the rest; re-simulated from zero, must reproduce g."""
import random, time
from threading import Timer
from collections import defaultdict
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool


def curriculum(n, k, rng):
    L = set()
    while len(L) < k:
        L.add(tuple(sorted(rng.sample(range(n), 3))))
    L = sorted(L); rng.shuffle(L); return L


def simulate(n, order, t, C):
    g = [0] * n; wrote = []
    for T in order:
        if sum(g[p] for p in T) < t:
            w = False
            for p in T:
                if g[p] < C: g[p] += 1; w = True
            if w: wrote.append(T)
    return g, wrote


def instance(n, c, t, C, rng):
    L = curriculum(n, int(round(c * n)), rng)
    g, wrote = simulate(n, L, t, C)          # L in lived (random) order
    return sorted(L), g, wrote, L            # published sorted; lived order returned for the order-dependence probe only


def order_probe(n, L, g, t, C, rng, m=100):
    """fraction of m random orders of the published curriculum that reproduce g; #distinct final states."""
    hit = 0; seen = set()
    for _ in range(m):
        o = L[:]; rng.shuffle(o); g2, _ = simulate(n, o, t, C)
        hit += (g2 == g); seen.add(tuple(g2))
    return hit / m, len(seen)


def _run(s, budget_left, deadline):
    s.conf_budget(max(1, budget_left))
    tl = deadline - time.time()
    if tl <= 0: return None
    tm = Timer(tl, lambda: s.interrupt()); tm.start()
    r = s.solve_limited(expect_interrupt=True); tm.cancel()
    return r


def find_cycle(nodes, out):
    """one directed cycle in graph (dict node -> list), or None; plus a topological order if acyclic."""
    color = {u: 0 for u in nodes}; order = []
    for r in nodes:
        if color[r]: continue
        stack = [(r, iter(out[r]))]; color[r] = 1; par = {r: None}
        while stack:
            u, it = stack[-1]
            nxt = next(it, None)
            if nxt is None:
                color[u] = 2; order.append(u); stack.pop(); continue
            if color[nxt] == 0:
                color[nxt] = 1; par[nxt] = u; stack.append((nxt, iter(out[nxt])))
            elif color[nxt] == 1:
                cyc = [nxt]; x = u
                path = [s_[0] for s_ in stack]
                i = path.index(nxt)
                return path[i:], None
    return None, order[::-1]


def solve(n, L, g, t, C, budget, tlim, max_rounds=100000):
    t0 = time.time()
    k = len(L)
    sat = lambda T: all(g[p] == C for p in T)
    noop = [sum(g[p] for p in T) >= t or sat(T) for T in L]
    cand = [j for j, T in enumerate(L) if all(g[p] >= 1 for p in T)]
    candset = set(cand)
    for j in range(k):
        if not noop[j] and j not in candset:
            return dict(res=False, conflicts=0, time=0, rounds=0, cands=len(cand), verified=None, note='infeasible')
    pool = IDPool(start_from=k + 1); w = lambda j: j + 1
    cl = []
    inc = defaultdict(list)
    for j in cand:
        for p in L[j]: inc[p].append(j)
    for j in range(k):
        if j not in candset: cl.append([-w(j)])
        elif not noop[j]: cl.append([w(j)])
    for p in range(n):
        if g[p] == 0: continue
        lits = [w(j) for j in inc[p]]
        if g[p] < C:
            enc = CardEnc.equals(lits, g[p], vpool=pool, encoding=EncType.seqcounter)
        else:
            enc = CardEnc.atleast(lits, C, vpool=pool, encoding=EncType.seqcounter)
        cl += enc.clauses
    # precedence literals
    pair = {}; nb = defaultdict(set)
    for p in range(n):
        us = inc[p]
        for i in range(len(us)):
            for jj in range(i + 1, len(us)):
                u, v = min(us[i], us[jj]), max(us[i], us[jj])
                if (u, v) not in pair: pair[u, v] = pool.id(('y', u, v)); nb[u].add(v); nb[v].add(u)
    def bef(u, v):
        return pair[u, v] if u < v else -pair[v, u]
    ntri = 0
    for p in range(n):
        us = sorted(inc[p])
        for a in range(len(us)):
            for b in range(a + 1, len(us)):
                for c in range(b + 1, len(us)):
                    u, v, x = us[a], us[b], us[c]
                    cl.append([-bef(u, v), -bef(v, x), -bef(x, u)]); cl.append([-bef(u, x), -bef(x, v), -bef(v, u)]); ntri += 1
    # guard for each candidate writer
    for T_ in cand:
        T = L[T_]
        alist = []; satl = []
        for p in T:
            others = [U for U in inc[p] if U != T_]
            # unary lower-bound counter s_j <= (#earlier writers on p >= j), j = 1..C
            prev = [None] * (C + 1)
            for U in others:
                b = pool.id(('b', U, T_))
                cl.append([-w(U), -bef(U, T_), b])
                cur = [None] * (C + 1)
                for jcnt in range(1, C + 1):
                    v = pool.id(('s', T_, p, U, jcnt)); cur[jcnt] = v
                    if prev[jcnt] is not None: cl.append([-prev[jcnt], v])
                    if jcnt == 1: cl.append([-b, v])
                    elif prev[jcnt - 1] is not None: cl.append([-prev[jcnt - 1], -b, v])
                prev = cur
            lits = [x for x in prev[1:] if x is not None]
            alist += lits
            satl.append(prev[C])
        if len(alist) > t - 1:
            enc = CardEnc.atmost(alist, t - 1, vpool=pool, encoding=EncType.seqcounter)
            for c_ in enc.clauses: cl.append([-w(T_)] + c_)
        # some port unsaturated at write time (a port without enough other candidates is trivially unsaturated)
        if all(x is not None for x in satl):
            cl.append([-w(T_)] + [-x for x in satl])
    tenc = time.time() - t0
    s = Cadical153(bootstrap_with=cl)
    deadline = time.time() + tlim; rounds = 0; r = None; order = None; ncut = 0
    while rounds < max_rounds:
        rounds += 1
        used = s.accum_stats().get('conflicts', 0)
        if used >= budget: r = None; break
        r = _run(s, budget - used, deadline)
        if not r: break
        m = set(l for l in s.get_model() if l > 0)
        S = [j for j in cand if w(j) in m]; Sset = set(S)
        out = {u: [] for u in S}
        for u in S:
            for v in nb[u]:
                if v in Sset and ((bef(u, v) in m) if bef(u, v) > 0 else (-bef(u, v) not in m)): out[u].append(v)
        cyc, order = find_cycle(S, out)
        if cyc is None: break
        cuts = 0
        while cyc is not None and cuts < 50:
            s.add_clause([-bef(cyc[i], cyc[(i + 1) % len(cyc)]) for i in range(len(cyc))]); ncut += 1; cuts += 1
            # remove one edge of the cycle and look for another
            out[cyc[0]].remove(cyc[1 % len(cyc)])
            cyc, _ = find_cycle(S, out)
        order = None; r = None
    dt = time.time() - t0; conf = s.accum_stats().get('conflicts', 0); s.delete()
    ok = None
    if order is not None:
        seq = [L[j] for j in order]; Ss = set(order)
        seq += [L[j] for j in range(k) if j not in Ss]
        g2, _ = simulate(n, seq, t, C); ok = (g2 == g)
    return dict(res=(True if order is not None else r), conflicts=conf, time=round(dt, 2), tenc=round(tenc, 2),
                rounds=rounds, cuts=ncut, cands=len(cand), pairs=len(pair), tri=ntri, ncl=len(cl), verified=ok)
