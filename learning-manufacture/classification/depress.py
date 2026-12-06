"""Exp 2: t=1 greedy learner with guards + weak depression.
Cell: n ports, gains in {0,1} (t=1, C=1).  Curriculum: k1 = c*n target lessons (sigma=1) and k0 = c0*n non-target
lessons (sigma=0), distinct random 3-sets, one pass in random order.
  sigma=1: fires iff some port is 1 (success -> no write); silent -> whole dose 0->1 on all 3 ports (= greedy packing).
  sigma=0: should stay silent; if it fires (some port is 1) that is an error -> depression: every dosed port p of the
           lesson with public mask R[lesson,p]=1 goes 1->0.  R ~ Bernoulli(q) iid, seeded and public.
           (Since a dosed port makes the lesson fire, the effect is exactly: masked ports are cleared.)
  q=0 is the pure t=1 greedy learner (non-targets inert): the control in the same encoding.
Inverse: given curriculum (with sigma), R and final state, find an order reproducing the final state.
Encoding: precedence literals only for lessons that share a port; transitivity on every triangle of the
overlap graph; per port the chain of its lessons: first/immediate-predecessor/last selectors, pre/post port values,
local update rules; longer precedence cycles cut lazily (CEGAR, incremental, conflicts accumulated).
Every found order is completed by a topological sort and re-simulated from zero."""
import random, time
from threading import Timer
from collections import defaultdict
from pysat.solvers import Cadical153

def instance(n, c, c0, q, rng):
    k1 = int(round(c*n)); k0 = int(round(c0*n)); L = set()
    while len(L) < k1+k0: L.add(tuple(sorted(rng.sample(range(n), 3))))
    L = sorted(L); rng.shuffle(L)
    sig = [1]*k1 + [0]*k0; rng.shuffle(sig)
    R = [tuple(1 if rng.random() < q else 0 for _ in range(3)) if s == 0 else (0, 0, 0) for s in sig]
    order = list(range(len(L))); rng.shuffle(order)
    g = simulate(n, L, sig, R, order)
    return L, sig, R, order, g

def simulate(n, L, sig, R, order):
    g = [0]*n
    for u in order:
        T = L[u]
        if sig[u] == 1:
            if all(g[p] == 0 for p in T):
                for p in T: g[p] = 1
        else:
            if any(g[p] for p in T):
                for j, p in enumerate(T):
                    if R[u][j]: g[p] = 0
    return g

class Enc:
    def __init__(self, n, L, sig, R, g):
        self.n, self.L, self.sig, self.R, self.g = n, L, sig, R, g
        self.top = 0; self.cl = []
        self.byp = defaultdict(list)
        for u, T in enumerate(L):
            for p in T: self.byp[p].append(u)
        self.pair = {}
        nb = defaultdict(set)
        for p, us in self.byp.items():
            for a in range(len(us)):
                for b in range(a+1, len(us)):
                    u, v = min(us[a], us[b]), max(us[a], us[b])
                    if (u, v) not in self.pair: self.pair[u, v] = self.new()
                    nb[u].add(v); nb[v].add(u)
        self.nb = nb
        # triangle transitivity
        for u in range(len(L)):
            for v in nb[u]:
                if v <= u: continue
                for w in nb[u] & nb[v]:
                    if w <= v: continue
                    self.cl.append([-self.bef(u, v), -self.bef(v, w), -self.bef(w, u)])
                    self.cl.append([-self.bef(u, w), -self.bef(w, v), -self.bef(v, u)])
        pre = {}; post = {}
        for p, us in self.byp.items():
            for u in us: pre[p, u] = self.new(); post[p, u] = self.new()
        for p, us in self.byp.items():
            for mu in us:
                fst = self.new(); sel = [fst]
                for lam in us:
                    if lam != mu: self.cl.append([-fst, -self.bef(lam, mu)])
                self.cl.append([-fst, -pre[p, mu]])           # initial state 0
                for lam in us:
                    if lam == mu: continue
                    im = self.new(); sel.append(im)
                    self.cl.append([-im, self.bef(lam, mu)])
                    for nu in us:
                        if nu != lam and nu != mu: self.cl.append([-im, -self.bef(lam, nu), -self.bef(nu, mu)])
                    self.cl.append([-im, -pre[p, mu], post[p, lam]]); self.cl.append([-im, pre[p, mu], -post[p, lam]])
                self.cl.append(sel)
                lst = self.new(); self.cl.append([-lst, post[p, mu] if g[p] else -post[p, mu]])
                for lam in us:
                    if lam != mu: self.cl.append([-lst, -self.bef(mu, lam)])
                self.cl.append([-lst] + [])  if False else None
                self.__dict__.setdefault('_last', defaultdict(list))[p].append(lst)
            self.cl.append(self._last[p])
        for p in range(n):
            if not self.byp.get(p) and g[p]: self.cl.append([])  # impossible
        for u, T in enumerate(L):
            if sig[u] == 1:
                w = self.new()
                self.cl.append([w] + [pre[p, u] for p in T])
                for p in T:
                    self.cl.append([-w, -pre[p, u]])
                    # post <-> pre or w
                    self.cl += [[-post[p, u], pre[p, u], w], [post[p, u], -pre[p, u]], [post[p, u], -w]]
            else:
                for j, p in enumerate(T):
                    if R[u][j]: self.cl.append([-post[p, u]])
                    else: self.cl += [[-post[p, u], pre[p, u]], [post[p, u], -pre[p, u]]]
    def new(self):
        self.top += 1; return self.top
    def bef(self, u, v):
        return self.pair[u, v] if u < v else -self.pair[v, u]

def find_cycles(nL, edges_dir):
    """edges_dir: adjacency u->[v]. Return (topo order or None, list of cycles)."""
    adj = edges_dir; color = [0]*nL; par = [-1]*nL; order = []; cycles = []
    for s in range(nL):
        if color[s]: continue
        stack = [(s, iter(adj[s]))]; color[s] = 1
        while stack:
            u, it = stack[-1]
            v = next(it, None)
            if v is None:
                color[u] = 2; order.append(u); stack.pop(); continue
            if color[v] == 0:
                color[v] = 1; par[v] = u; stack.append((v, iter(adj[v])))
            elif color[v] == 1:
                cyc = [u]; x = u
                while x != v: x = par[x]; cyc.append(x)
                cycles.append(cyc[::-1])
    if cycles: return None, cycles
    return order[::-1], []

def solve(n, L, sig, R, g, budget, tlim, max_rounds=5000):
    t0 = time.time(); E = Enc(n, L, sig, R, g); tenc = time.time()-t0
    s = Cadical153(bootstrap_with=[c for c in E.cl if c is not None])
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
        adj = [[] for _ in L]
        for (u, v), var in E.pair.items():
            if val(var): adj[u].append(v)
            else: adj[v].append(u)
        order, cycles = find_cycles(len(L), adj)
        if order is not None: res = True; break
        for cyc in cycles:
            lits = [-E.bef(cyc[i], cyc[(i+1) % len(cyc)]) for i in range(len(cyc))]
            s.add_clause(lits); cuts += 1
    conf = s.accum_stats().get('conflicts', 0); s.delete()
    ok = None
    if res is True: ok = (simulate(n, L, sig, R, order) == g)
    return dict(res=res, conflicts=conf, time=round(time.time()-t0, 2), tenc=round(tenc, 2), rounds=rounds, cuts=cuts,
                nvars=E.top, ncl=len(E.cl), verified=ok)
