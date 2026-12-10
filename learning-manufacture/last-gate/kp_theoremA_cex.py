# Erratum to KP's Theorem A (CIRCUIT-RUNGS.md 5.5): a 4-regular host with injective scopes and a
# cut J with L_J = 13, L_Jc = inf, but 3|dJ| = n + 3N/4 > n (N divisible by 4; host of LK).
# Closing costs are recomputed from their definition, by Knuth's least-fixed-point algorithm,
# and cross-checked by plain fixed-point iteration. Also checked: Lemma 3 per side, the boundary
# identity 4|dJ| - m = 2e0 + e1 - e3, the Lean bound 12|dJ| <= 4n + 3tau(3), the corrected bound
# 12|dJ| <= 4n + tau5 (tau5: free variables with s1 in {3, 4}), and d_J = 4, d_Jc = 0.
# Deterministic, no solver.   python3 kp_theoremA_cex.py [N ...]   (default: 4 8)
import heapq, math, sys
INF = math.inf

def host(N):
    """LK's host. Returns (n, scopes of J, scopes of Jc)."""
    assert N % 4 == 0
    nv = [0]
    def new(k):
        nv[0] += k
        return list(range(nv[0] - k, nv[0]))
    J, bd = [], []
    def b():
        v = new(1)[0]; bd.append(v); return v
    T = new(N)
    for t in T: J.append((t, b(), b()))                    # f1: s1(T) = 2
    T3 = new(3 * N)
    for i, u in enumerate(T3): J.append((u, b(), T[i // 3]))   # s1(T3) = 3
    T4 = new(9 * N)
    for i, u in enumerate(T4): J.append((u, b(), T3[i // 3]))  # s1(T4) = 4
    W = new(27 * N)
    for i, w in enumerate(W): J.append((w, b(), T4[i // 3]))   # cores (s1 = 5), deficient
    M = 81 * N; U = new(M)
    for i, w in enumerate(W):                                  # three u per w, no triangle
        for a in range(3): J.append((w, U[i + a * M // 3], b()))
    for i in range(M): J.append((U[i], U[(i + 1) % M], b()))   # Moebius ladder on U (cubic)
    for i in range(M // 2): J.append((U[i], U[i + M // 2], b()))
    B = len(bd); F = new(3 * B // 2); K = len(F)               # Jc: all f2, Jc-degree 3 on dJ
    edges = [(i, (i + 1) % K) for i in range(K)] + [(i, (i + 2) % K) for i in range(K)]
    Jc = [(F[x], F[y], bd[t % B]) for t, (x, y) in enumerate(edges)]
    return nv[0], J, Jc

def sides(n, H, inJ):
    inc = [[] for _ in range(n)]
    for j, sc in enumerate(H):
        for v in sc: inc[v].append(j)
    bdry = [any(inJ[j] for j in inc[v]) and not all(inJ[j] for j in inc[v]) for v in range(n)]
    return inc, bdry

def costs_knuth(H, inc, bdry, S):
    """s[(v, j')] = sum_{u in j', u != v} c(u, j') for free v of side S, and
    c[(v, j)] = min_{j' contains v, j' != j} s[(v, j')]: least fixed point, Knuth's algorithm."""
    c, s, final = {}, {}, set()
    need = {(v, jp): sum(1 for u in H[jp] if u != v and not bdry[u])
            for jp in S for v in H[jp] if not bdry[v]}
    part = {key: sum(1 for u in H[key[1]] if u != key[0] and bdry[u]) for key in need}
    pq = []
    def ready(v, jp):
        s[(v, jp)] = part[(v, jp)]
        for j in inc[v]:
            if j != jp: heapq.heappush(pq, (s[(v, jp)], v, j))
    for key, k in need.items():
        if k == 0: ready(*key)
    while pq:
        x, v, j = heapq.heappop(pq)
        if (v, j) in final: continue
        final.add((v, j)); c[(v, j)] = x
        for v2 in H[j]:
            if v2 != v and not bdry[v2]:
                need[(v2, j)] -= 1; part[(v2, j)] += x
                if need[(v2, j)] == 0: ready(v2, j)
    return c, s

def costs_iter(H, inc, bdry, S):
    """The same least fixed point by plain iteration from c = inf (independent check)."""
    c = {(v, j): INF for j in S for v in H[j] if not bdry[v]}
    val = lambda u, j: 1 if bdry[u] else c[(u, j)]
    while True:
        ch = False
        for (v, j) in c:
            x = min(sum(val(u, jp) for u in H[jp] if u != v) for jp in inc[v] if jp != j)
            if x < c[(v, j)]: c[(v, j)] = x; ch = True
        if not ch: return c

def girth(adj):
    g = INF
    for r in range(len(adj)):
        dist, par, q = {r: 0}, {r: -1}, [r]
        for x in q:
            for y, e in adj[x]:
                if e == par[x]: continue
                if y in dist: g = min(g, dist[x] + dist[y] + 1)
                else: dist[y] = dist[x] + 1; par[y] = e; q.append(y)
            if 2 * dist[x] + 1 >= g: break
    return g

def main(N):
    n, J, Jc = host(N)
    H = J + Jc; m = len(H); inJ = [True] * len(J) + [False] * len(Jc)
    inc, bdry = sides(n, H, inJ)
    assert all(len(set(sc)) == 3 for sc in H), 'scopes not injective'
    assert all(len(l) == 4 for l in inc) and 3 * m == 4 * n, 'host not 4-regular'
    B = sum(bdry)
    print(f'N = {N}: n = {n} (= 2919N/4), m = {m}, |J| = {len(J)}, |Jc| = {len(Jc)}, |dJ| = {B}')
    e = [0] * 4; tau = {}; L = {}
    for name, S in (('J', range(len(J))), ('Jc', range(len(J), m))):
        S = list(S)
        c, s = costs_knuth(H, inc, bdry, S)
        assert {k: v for k, v in costs_iter(H, inc, bdry, S).items() if v < INF} == c
        cv = lambda v, j: 1 if bdry[v] else c.get((v, j), INF)
        cost = {j: sum(cv(v, j) for v in H[j]) for j in S}
        L[name] = min(cost.values())
        free = sorted({v for j in S for v in H[j] if not bdry[v]})
        s1 = {v: min(s.get((v, jp), INF) for jp in inc[v]) for v in free}
        fi = [sum(1 for j in S if sum(not bdry[v] for v in H[j]) == i) for i in range(4)]
        e = [a + x for a, x in zip(e, fi)]
        hist = {}
        for v in free: hist[s1[v]] = hist.get(s1[v], 0) + 1
        print(f'  side {name}: L = {L[name]}, |F| = {len(free)}, f0..f3 = {fi}, '
              f's1 histogram (s1 <= 6) = {sorted((k, x) for k, x in hist.items() if k <= 6)}')
        for th in range(3, 6):
            if 3 * th - 2 > L[name]: continue
            t = sum(1 for v in free if s1[v] < th)
            ts = sum(1 for v in free if math.ceil(th / 2) <= s1[v] <= th - 1)
            tau[(name, th)] = (t, ts)
            ok = 2 * len(S) <= 4 * len(free) - 2 * t + 3 * ts
            print(f'    Lemma 3 at theta = {th}: |S| = {len(S)} <= 2|F| - tau + 1.5 tau(theta)'
                  f' = {2 * len(free) - t + 1.5 * ts}  [{"holds" if ok else "FAILS"}]'
                  f'  (tau = {t}, tau(theta) = {ts})')
            assert ok
    t3 = tau[('J', 3)][0] + tau[('Jc', 3)][0]
    t5, ts5 = (tau[('J', 5)][i] + tau[('Jc', 5)][i] for i in (0, 1))
    assert min(L.values()) >= 13 and t3 == e[1] and t5 == t3 + ts5
    print(f'  Theorem A claims sum_dJ deg = {4 * B} <= m = {m} and |dJ| <= n/3 - tau/8 = '
          f'{n / 3 - t5 / 8:.2f}; in fact 3|dJ| - n = {3 * B - n} (= 3N/4): '
          f'{"Theorem A FAILS" if 4 * B > m else "holds"}')
    assert 4 * B - m == 2 * e[0] + e[1] - e[3] and 4 * B > m and 4 * (3 * B - n) == 3 * N
    print(f'  identity 4|dJ| - m = 2e0 + e1 - e3: {4 * B - m} = {2 * e[0] + e[1] - e[3]}')
    print(f'  KP\'s step: theta = 3 has tau(3) = {t3} <= tau/2 = {t5 / 2}'
          ' (tau counted at theta = 5),'
          f' but Lemma 3 at theta = 3 only gives m <= 2(n - |dJ|) + tau(3)/2: '
          f'{m} <= {2 * (n - B) + t3 / 2}')
    print(f'  Lean boundary_bound_three: 12|dJ| = {12 * B} <= 4n + 3 tau(3) = {4 * n + 3 * t3}'
          f'  (tight iff e3 = 0)')
    print(f'  corrected bound (R7): 12|dJ| = {12 * B} <= 4n + tau5 = {4 * n + ts5}')
    assert 12 * B <= 4 * n + 3 * t3 and 12 * B <= 4 * n + ts5
    # stopping distances: Jc has no private variable at all; J has a 4-cycle of the ladder
    assert all(sum(not inJ[j] for j in inc[v]) == 3 for v in range(n) if bdry[v])
    jb = [j for j in range(len(J)) if sum(not bdry[v] for v in H[j]) == 2]
    adj = {}
    for j in jb:
        x, y = [v for v in H[j] if not bdry[v]]
        adj.setdefault(x, []).append((y, j)); adj.setdefault(y, []).append((x, j))
    keys = sorted(adj); idx = {v: i for i, v in enumerate(keys)}
    g = girth([[(idx[y], j) for y, j in adj[v]] for v in keys])
    assert all(sum(inJ[j] for j in inc[v]) == 1 for v in range(n) if bdry[v]) and e[3] == 0
    U0 = J[len(J) - 81 * N - 81 * N // 2][0]; M = 81 * N; h = M // 2
    ladder = {frozenset(sc[:2]): j for j, sc in enumerate(J) if not bdry[sc[0]] and
              not bdry[sc[1]] and sc[0] >= U0 and sc[1] >= U0}
    cyc = [ladder[frozenset((U0 + a, U0 + b2))]
           for a, b2 in ((0, 1), (1, 1 + h), (h, 1 + h), (0, h))]
    deg = {}
    for j in cyc:
        for v in H[j]: deg[v] = deg.get(v, 0) + 1
    assert all(deg[v] >= 2 for v in deg if not bdry[v])
    priv = sum(1 for v in deg if deg[v] == 1)
    print(f'  d_Jc = 0 (every boundary variable has Jc-degree 3, so Jc itself is stuck with no '
          f'private variable); d_J = min(L_J, girth {g} of the f2 graph of J) = {min(L["J"], g)}, '
          f'attained by a ladder 4-cycle with {priv} private boundary variables')

if __name__ == '__main__':
    for N in (map(int, sys.argv[1:]) if len(sys.argv) > 1 else (4, 8)):
        main(N)
    print(f'corrected Corollary B\' constant for A5: (2/3) ln2/ln60 + 1/39 = '
          f'{2 / 3 * math.log(2) / math.log(60) + 1 / 39:.4f}')
