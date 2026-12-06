"""Exp 2 encoding v2 (event-based; exact for this law).
Law (see depress.py): t=1, C=1; target lessons write 0->1 on all 3 ports iff all 3 are 0; a non-target lesson that fires
clears its masked ports.  Because a non-target fires exactly when one of its ports is dosed, its effect is always
"masked ports := 0" (a no-op if they are already 0).
Reformulation of 'find an order reproducing g':
  choose active writers (targets that write) and active clearers (non-targets placed where they matter) and a
  precedence order on active lessons that share a port such that, for every port p,
   (1) between any two active writers of p there is an active clearer of p (a write needs p = 0);
   (2) g_p = 1  iff  p has an active event and its last event is a write;
  and (3) every inactive target overlaps an active writer (it is replayed right after that writer, when it is
  blocked); inactive non-targets are replayed first (all ports 0 -> no-op).
  Lessons whose events are independent commute, so any linear extension works.
q = 0: no clearers -> (1),(2) are exactly 'exact cover of W', i.e. the t=1 baseline formula (+ redundant maximality).
Precedence literals exist only for pairs sharing a port that has a clearer; triangle transitivity is eager,
longer cycles among active lessons are cut lazily (CEGAR; conflicts accumulate).  Every found history is
re-simulated from zero."""
import time
from threading import Timer
from collections import defaultdict
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from depress import instance, simulate, find_cycles

def build(n, L, sig, R):
    W = defaultdict(list); K = defaultdict(list)
    for u, T in enumerate(L):
        for j, p in enumerate(T):
            if sig[u] == 1: W[p].append(u)
            elif R[u][j]: K[p].append(u)
    return W, K

def solve(n, L, sig, R, g, budget, tlim, max_rounds=20000):
    t0 = time.time()
    W, K = build(n, L, sig, R)
    nL = len(L); pool = IDPool(start_from=nL+1); a = lambda u: u+1
    cl = []
    pair = {}; nb = defaultdict(set)
    def bef(u, v):
        if u < v: return pair[u, v]
        return -pair[v, u]
    for p in range(n):
        if not K[p]: continue
        us = W[p] + K[p]
        for i in range(len(us)):
            for j in range(i+1, len(us)):
                u, v = min(us[i], us[j]), max(us[i], us[j])
                if (u, v) not in pair: pair[u, v] = pool.id(('b', u, v)); nb[u].add(v); nb[v].add(u)
    for u in list(nb):
        for v in nb[u]:
            if v <= u: continue
            for w in nb[u] & nb[v]:
                if w <= v: continue
                cl.append([-bef(u, v), -bef(v, w), -bef(w, u)]); cl.append([-bef(u, w), -bef(w, v), -bef(v, u)])
    for u in range(nL):     # non-targets with empty mask never matter
        if sig[u] == 0 and not any(R[u]): cl.append([-a(u)])
    for p in range(n):
        Wp, Kp = W[p], K[p]
        if not Kp:
            if g[p]:
                cl += CardEnc.equals([a(u) for u in Wp], 1, vpool=pool, encoding=EncType.pairwise).clauses if Wp else [[]]
            else:
                cl += [[-a(u)] for u in Wp]
            continue
        # (1) writers separated by a clearer
        for i in range(len(Wp)):
            for j in range(len(Wp)):
                if i == j: continue
                u, v = Wp[i], Wp[j]
                zs = []
                for d in Kp:
                    z = pool.id(('z', p, u, v, d)); zs.append(z)
                    cl += [[-z, a(d)], [-z, bef(u, d)], [-z, bef(d, v)]]
                cl.append([-a(u), -a(v), -bef(u, v)] + zs)
        # (2) final value
        if g[p]:
            cl.append([a(u) for u in Wp] if Wp else [])
            for d in Kp:
                ys = []
                for w in Wp:
                    y = pool.id(('y', p, d, w)); ys.append(y); cl += [[-y, a(w)], [-y, bef(d, w)]]
                cl.append([-a(d)] + ys)
        else:
            for w in Wp:
                ys = []
                for d in Kp:
                    y = pool.id(('y', p, w, d)); ys.append(y); cl += [[-y, a(d)], [-y, bef(w, d)]]
                cl.append([-a(w)] + ys)
    # (3) inactive targets are blocked by some active writer
    byp = defaultdict(list)
    for u, T in enumerate(L):
        if sig[u] == 1:
            for p in T: byp[p].append(u)
    for u, T in enumerate(L):
        if sig[u] == 1:
            ov = sorted({w for p in T for w in byp[p] if w != u})
            cl.append([a(u)] + [a(w) for w in ov])
    tenc = time.time()-t0
    s = Cadical153(bootstrap_with=cl)
    deadline = time.time()+tlim; rounds = 0; cuts = 0; res = None; order = None
    while rounds < max_rounds:
        rounds += 1
        used = s.accum_stats().get('conflicts', 0)
        if used >= budget: res = None; break
        s.conf_budget(max(1, budget-used)); tl = deadline-time.time()
        if tl <= 0: res = None; break
        tm = Timer(tl, lambda: s.interrupt()); tm.start()
        r = s.solve_limited(expect_interrupt=True); tm.cancel()
        if not r: res = r; break
        m = s.get_model(); val = lambda v: m[v-1] > 0
        act = [val(a(u)) for u in range(nL)]
        adj = [[] for _ in range(nL)]
        for (u, v), var in pair.items():
            if act[u] and act[v]:
                if val(var): adj[u].append(v)
                else: adj[v].append(u)
        topo, cycles = find_cycles(nL, adj)
        if topo is not None:
            res = True
            topo = [u for u in topo if act[u]]
            # build explicit order: inactive non-targets first; each inactive target right after an overlapping writer
            after = defaultdict(list); first = [u for u in range(nL) if not act[u] and sig[u] == 0]
            wset = {u for u in topo if sig[u] == 1}
            for u in range(nL):
                if not act[u] and sig[u] == 1:
                    w = next(w for p in L[u] for w in byp[p] if w in wset)
                    after[w].append(u)
            order = first[:]
            for u in topo: order.append(u); order += after[u]
            break
        for cyc in cycles:
            s.add_clause([-bef(cyc[i], cyc[(i+1) % len(cyc)]) for i in range(len(cyc))]); cuts += 1
    conf = s.accum_stats().get('conflicts', 0); s.delete()
    ok = None
    if res is True: ok = (sorted(order) == list(range(nL)) and simulate(n, L, sig, R, order) == g)
    return dict(res=res, conflicts=conf, time=round(time.time()-t0, 2), tenc=round(tenc, 2), rounds=rounds, cuts=cuts,
                nvars=pool.top, ncl=len(cl), npairs=len(pair), verified=ok)
