"""Preload gadget for 2-port lessons, t >= 3, C >= t (unclipped regime).

Peel rule (lived_iff, t <= C, 2-port lessons): writer uv can be the last write iff deg(u)+deg(v) <= t+1
(degrees in the current writer graph).  Gadget (K, r): attached to a port v by the edge v-r.
  STUCK   : if deg(v) >= t-1 (v still has an original writer besides its t-2 preload edges),
            no edge of K + vr can be peeled;
  RELEASE : if deg(v) = t-2 (only preload edges left), K + vr peels completely.
So every preload edge at v is written before every original edge at v: a permanent load of t-2.
"""
import random, itertools, sys


def peel_edges(edges, fixed_deg, removable):
    """Greedy peel of `removable` edges; fixed_deg adds phantom degree that never disappears."""
    E = list(edges)
    while True:
        deg = dict(fixed_deg)
        for (a, b) in E:
            deg[a] = deg.get(a, 0) + 1; deg[b] = deg.get(b, 0) + 1
        for j, (a, b) in enumerate(E):
            if (a, b) in removable and deg[a] + deg[b] <= T + 1:
                E.pop(j); break
        else:
            return E


def check_gadget(K, r, t):
    global T
    T = t
    edges = list(K) + [('v', r)]
    rem = set(edges)
    stuck = peel_edges(edges, {'v': t - 2}, rem)      # deg(v) = 1 + (t-2) >= t-1: one original edge left
    release = peel_edges(edges, {'v': t - 3}, rem)    # deg(v) = t-2: only preloads
    return len(stuck) == len(edges) and release == []


def connected(K):
    adj = {}
    for a, b in K:
        adj.setdefault(a, set()).add(b); adj.setdefault(b, set()).add(a)
    start = next(iter(adj)); seen = {start}; st = [start]
    while st:
        x = st.pop()
        for y in adj[x]:
            if y not in seen:
                seen.add(y); st.append(y)
    return len(seen) == len(adj)


def find_gadget(t, rng, tries=200000):
    if t == 3:
        K = [('h1', 'r'), ('h1', 'c1'), ('h2', 'r'), ('h2', 'c2'), ('h3', 'c1'), ('h3', 'c2'), ('h4', 'c1'), ('h4', 'c2')]
        return K, 'r'
    if t == 4:
        V = ['r', 'a', 'b', 'c', 'd']
        K = [e for e in itertools.combinations(V, 2) if set(e) not in ({'r', 'a'}, {'r', 'b'}, {'c', 'd'})]
        return K, 'r'
    for _ in range(tries):
        N = rng.randint(5, 16)
        degs = [2] + [rng.choice([3, t - 1]) for _ in range(N - 1)]
        if sum(degs) % 2:
            continue
        stubs = [i for i, d in enumerate(degs) for _ in range(d)]
        rng.shuffle(stubs)
        K = set()
        ok = True
        for a, b in zip(stubs[::2], stubs[1::2]):
            if a == b or (min(a, b), max(a, b)) in K:
                ok = False; break
            K.add((min(a, b), max(a, b)))
        if not ok:
            continue
        K = [(('k', a) if a else 'r', ('k', b) if b else 'r') for a, b in K]
        if connected(K) and check_gadget(K, 'r', t):
            return K, 'r'
    return None


if __name__ == '__main__':
    rng = random.Random(3)
    for t in range(3, 8):
        res = find_gadget(t, rng)
        if res is None:
            print('t=%d: no gadget found' % t); continue
        K, r = res
        print('t=%d: gadget with %d ports, %d edges, check=%s' % (t, len({x for e in K for x in e}), len(K), check_gadget(K, r, t)))


def explicit_gadget(t):
    """Hubs of degree t-1, connectors of degree 3 (r: 2 inside K), bipartite, plus E_hh in {0,2}
    hub-hub edges on a path h0-h1-h2 when t = 1 mod 3.  |H|(t-1) = 3|Cn| - 1 + 2 E_hh."""
    if t == 3:
        return find_gadget(3, None)
    if t == 4:
        return find_gadget(4, None)
    Ehh = 2 if (t - 1) % 3 == 0 else 0
    for h in range(3, 60):
        rhs = h * (t - 1) - 2 * Ehh + 1
        if rhs % 3 == 0 and rhs // 3 >= t - 1:
            nc = rhs // 3; break
    hubs = ['h%d' % i for i in range(h)]
    conn = ['r'] + ['c%d' % i for i in range(1, nc)]
    need = {x: t - 1 for x in hubs}
    K = []
    if Ehh:
        K += [('h0', 'h1'), ('h1', 'h2')]
        need['h0'] -= 1; need['h1'] -= 2; need['h2'] -= 1
    cneed = {x: 3 for x in conn}; cneed['r'] = 2
    # greedy bipartite realisation (Gale-Ryser style: always serve the hub with most need)
    while any(need.values()):
        hb = max(hubs, key=lambda x: need[x])
        cands = sorted([c for c in conn if cneed[c] > 0 and (hb, c) not in K], key=lambda c: -cneed[c])
        if len(cands) < need[hb]:
            return None
        for c in cands[:need[hb]]:
            K.append((hb, c)); cneed[c] -= 1
        need[hb] = 0
    if any(cneed.values()):
        return None
    return K, 'r'


def gadget_for(t):
    return explicit_gadget(t)


if __name__ == '__main__':
    for t in range(3, 13):
        res = explicit_gadget(t)
        if res is None:
            print('explicit t=%d: construction failed' % t); continue
        K, r = res
        print('explicit t=%d: %d ports, %d edges, connected=%s, stuck/release check=%s'
              % (t, len({x for e in K for x in e}), len(K), connected(K), check_gadget(K, r, t)))
