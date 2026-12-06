"""Exact inverse solver for guarded monotone rules with t>=2 (where order collapse of the count CSP fails).
Adapted from learning-manufacture/classification/unguarded-control/capped.py (copied logic, k-generic, both modes):
writer vars + count constraints (from rules.allowed / forced) + precedence literals per pair of candidates sharing
a port (same-port triangles eager, other cycles cut lazily) + guard: for writer T,
sum_p min(C, #earlier writers on p) <= t-1 ; (clip: some port unsaturated is implied by counts for allnone).
Found history -> topological order of writers then the rest, re-simulated from zero."""
import time, itertools
from threading import Timer
from collections import defaultdict
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from rules import constraints, simulate
import measure

def find_cycle(nodes, out):
    color = {u: 0 for u in nodes}; order = []
    for r0 in nodes:
        if color[r0]: continue
        stack = [(r0, iter(out[r0]))]; color[r0] = 1
        while stack:
            u, it = stack[-1]
            nxt = next(it, None)
            if nxt is None:
                color[u] = 2; order.append(u); stack.pop(); continue
            if color[nxt] == 0:
                color[nxt] = 1; stack.append((nxt, iter(out[nxt])))
            elif color[nxt] == 1:
                path = [s_[0] for s_ in stack]; i = path.index(nxt)
                return path[i:], None
    return None, order[::-1]

def solve(r, n, L, g, budget, tlim, fixS=None):
    t0 = time.time(); k = len(L); t = r['t']; C = r['C']
    inc_all, A, fixed = constraints(r, n, L, g)
    cl = measure.encode(n, L, A, inc_all, fixed, r)
    w = lambda j: j + 1
    pool = IDPool(start_from=max([abs(l) for c in cl for l in c] + [k]) + 1)
    if fixS is not None:
        Ss = set(fixS); cl += [[w(j)] if j in Ss else [-w(j)] for j in range(k)]
    cand = [j for j in range(k) if fixed.get(j, 1) == 1]
    candset = set(cand)
    inc = defaultdict(list)
    for j in cand:
        for p in L[j]: inc[p].append(j)
    pair = {}; nb = defaultdict(set)
    for p in range(n):
        us = inc[p]
        for i in range(len(us)):
            for jj in range(i + 1, len(us)):
                u, v = min(us[i], us[jj]), max(us[i], us[jj])
                if (u, v) not in pair: pair[u, v] = pool.id(('y', u, v)); nb[u].add(v); nb[v].add(u)
    bef = lambda u, v: pair[u, v] if u < v else -pair[v, u]
    for p in range(n):
        us = sorted(inc[p])
        for a, b, c in itertools.combinations(us, 3):
            cl.append([-bef(a, b), -bef(b, c), -bef(c, a)]); cl.append([-bef(a, c), -bef(c, b), -bef(b, a)])
    for T_ in cand:
        T = L[T_]; alist = []; satl = []
        for p in T:
            others = [U for U in inc[p] if U != T_]
            prev = [None] * (C + 1)
            for U in others:
                b = pool.id(('b', U, T_))
                cl.append([-w(U), -bef(U, T_), b])
                cur = [None] * (C + 1)
                for jc in range(1, C + 1):
                    v = pool.id(('s', T_, p, U, jc)); cur[jc] = v
                    if prev[jc] is not None: cl.append([-prev[jc], v])
                    if jc == 1: cl.append([-b, v])
                    elif prev[jc - 1] is not None: cl.append([-prev[jc - 1], -b, v])
                prev = cur
            alist += [x for x in prev[1:] if x is not None]
            satl.append(prev[C])
        if len(alist) > t - 1:
            enc = CardEnc.atmost(alist, t - 1, vpool=pool, encoding=EncType.seqcounter)
            for c_ in enc.clauses: cl.append([-w(T_)] + c_)
        if r['mode'] == 'clip' and all(x is not None for x in satl):
            cl.append([-w(T_)] + [-x for x in satl])
    s = Cadical153(bootstrap_with=cl)
    deadline = t0 + tlim; rounds = 0; res = None; order = None
    while True:
        rounds += 1
        used = s.accum_stats().get('conflicts', 0)
        if used >= budget or time.time() > deadline: res = None; break
        s.conf_budget(budget - used)
        tm = Timer(max(0.01, deadline - time.time()), lambda: s.interrupt()); tm.start()
        rr = s.solve_limited(expect_interrupt=True); tm.cancel()
        if not rr: res = rr; break
        m = set(l for l in s.get_model() if l > 0)
        S = [j for j in cand if w(j) in m]; Sset = set(S)
        out = {u: [] for u in S}
        for u in S:
            for v in nb[u]:
                if v in Sset and ((bef(u, v) in m) if bef(u, v) > 0 else (-bef(u, v) not in m)): out[u].append(v)
        cyc, order = find_cycle(S, out)
        if cyc is None: res = True; break
        cuts = 0
        while cyc is not None and cuts < 50:
            s.add_clause([-bef(cyc[i], cyc[(i + 1) % len(cyc)]) for i in range(len(cyc))]); cuts += 1
            out[cyc[0]].remove(cyc[1 % len(cyc)])
            cyc, _ = find_cycle(S, out)
        order = None
    conf = s.accum_stats().get('conflicts', 0); s.delete()
    ok = None
    if res and order is not None:
        Ss = set(order); seq = [L[j] for j in order] + [L[j] for j in range(k) if j not in Ss]
        g2, _ = simulate(r, n, seq); ok = (g2 == g)
    return dict(res=res, conflicts=conf, time=round(time.time() - t0, 2), rounds=rounds, verified=ok,
                unfixed=k - len(fixed))
