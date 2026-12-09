"""Core model of a guarded learning law on one cell (exact, small instances).

State g : ports -> {0..C}.  Curriculum c : list of lessons (tuples of distinct ports; repeats allowed).
Law parameters: threshold t, cap C, dose d (int), guard in
  'sum'  : T writes iff sum_{p in T} g_p < t  and some port of T is below C   (OrderDegeneracy.Passes)
  'max'  : T writes iff max_{p in T} g_p < t and some port of T is below C   (per-port guard)
  'veto' : T writes iff every port of T has g_p + d <= C (all-or-none, no threshold)
  'none' : T writes iff some port of T is below C (unguarded, clipped)
A write adds d to every port of T, capped at C.  One pass: every lesson is presented once, in an order.
"""
import itertools
from functools import lru_cache


def passes(law, g, T):
    t, C, d, guard = law
    if not T:
        return False
    if guard == 'sum':
        return sum(g[p] for p in T) < t and any(g[p] < C for p in T)
    if guard == 'max':
        return max(g[p] for p in T) < t and any(g[p] < C for p in T)
    if guard == 'veto':
        return all(g[p] + d <= C for p in T)
    if guard == 'none':
        return any(g[p] < C for p in T)
    raise ValueError(guard)


def write(law, g, T):
    t, C, d, guard = law
    g = list(g)
    for p in T:
        g[p] = min(C, g[p] + d)
    return tuple(g)


def run(law, n, c, order):
    g = (0,) * n
    W = []
    for i in order:
        if passes(law, g, c[i]):
            g = write(law, g, c[i]); W.append(i)
    return g, W


def finals_perm(law, n, c):
    """All final states over all distinct orders (brute force)."""
    out = set()
    seen = set()
    for order in itertools.permutations(range(len(c))):
        key = tuple(c[i] for i in order)
        if key in seen:
            continue
        seen.add(key)
        out.add(run(law, n, c, order)[0])
    return out


def state_of(law, n, c, S):
    """State after writing exactly the lessons in S (any valid order): min(C, d*count)."""
    t, C, d, guard = law
    cnt = [0] * n
    for i in S:
        for p in c[i]:
            cnt[p] += 1
    return tuple(min(C, d * x) for x in cnt)


def peelable(law, n, c, S):
    """Greedy peeling: repeatedly remove a writer that passes its guard at the state of the others."""
    S = list(S)
    while S:
        for j, i in enumerate(S):
            rest = S[:j] + S[j + 1:]
            if passes(law, state_of(law, n, c, rest), c[i]):
                S = rest
                break
        else:
            return False
    return True


def finals_dp(law, n, c):
    """Order-free exact lived set: S reachable (subset DP) and all non-writers blocked at F(S)."""
    m = len(c)
    R = [False] * (1 << m)
    R[0] = True
    st = {}
    for mask in range(1 << m):
        S = [i for i in range(m) if mask >> i & 1]
        g = state_of(law, n, c, S)
        st[mask] = g
        if mask:
            R[mask] = any(R[mask ^ (1 << i)] and passes(law, st[mask ^ (1 << i)], c[i]) for i in S)
    out = set()
    for mask in range(1 << m):
        if not R[mask]:
            continue
        g = st[mask]
        if all(not passes(law, g, c[i]) for i in range(m) if not mask >> i & 1):
            out.add(g)
    return out


def lived_witnesses(law, n, c, g):
    """All writer sets S (as sorted tuples) that realise target g (DP characterisation)."""
    m = len(c)
    res = []
    for mask in range(1 << m):
        S = [i for i in range(m) if mask >> i & 1]
        if state_of(law, n, c, S) != tuple(g):
            continue
        if any(passes(law, tuple(g), c[i]) for i in range(m) if not mask >> i & 1):
            continue
        if peelable(law, n, c, S):
            res.append(tuple(S))
    return res


def lived_search(law, n, c, g, forced=(), want_all=False):
    """Backtracking search for a writer set S realising g (counts + blocked + peel).
    Exact for fixed-dose clip laws ('sum','max','none'); usable on larger instances.
    Counts: port p with g_p < C needs exactly g_p/d writers (if not divisible: impossible),
    port with g_p == C needs >= ceil(C/d) writers."""
    t, C, d, guard = law
    m = len(c)
    g = tuple(g)
    need_lo, need_hi = [], []
    for p in range(n):
        if g[p] < C:
            if g[p] % d:
                return [] if want_all else None
            need_lo.append(g[p] // d); need_hi.append(g[p] // d)
        else:
            k = -(-C // d)
            need_lo.append(k); need_hi.append(10 ** 9)
    # non-writers must be blocked at g: lessons passing at g are forced writers
    must = set(forced) | {i for i in range(m) if passes(law, g, c[i])}
    order = sorted(range(m), key=lambda i: (i not in must, i))
    deg_left = [0] * n
    for i in range(m):
        for p in c[i]:
            deg_left[p] += 1
    cnt = [0] * n
    sols = []

    def rec(j, S):
        if j == m:
            if all(need_lo[p] <= cnt[p] <= need_hi[p] for p in range(n)) and peelable(law, n, c, S):
                sols.append(tuple(sorted(S)))
                return not want_all
            return False
        i = order[j]
        T = c[i]
        for p in T:
            deg_left[p] -= 1
        # option: take
        ok = False
        if all(cnt[p] + 1 <= need_hi[p] for p in T):
            for p in T:
                cnt[p] += 1
            if all(cnt[p] + deg_left[p] >= need_lo[p] for p in T):
                if rec(j + 1, S + [i]):
                    ok = True
            for p in T:
                cnt[p] -= 1
        if not ok and i not in must:
            if all(cnt[p] + deg_left[p] >= need_lo[p] for p in T):
                if rec(j + 1, S):
                    ok = True
        for p in T:
            deg_left[p] += 1
        return ok

    rec(0, [])
    if want_all:
        return sols
    return sols[0] if sols else None
