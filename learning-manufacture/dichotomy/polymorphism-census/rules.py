"""D2 rule family, simulation, and the rule -> per-port count-constraint map (history language).

Single cell, ports g_p in {0..C}, curriculum of distinct k-sets ("lessons"), one pass.
LIVED rules (writer status decided by the rule):
  guard on : lesson is in error iff sum_{p in T} g_p < t ; guard off: always in error
  mode clip    : an erroring lesson adds +1 to each of its ports with g_p < C
  mode allnone : an erroring lesson adds +1 to all its ports iff none is saturated, else nothing
  (no depression: monotone state)
FREE rules (writer status exogenous / hidden gate, e.g. unobserved reward): every lesson may or may not write;
  port update dose: toggle (g = N mod 2), or (g = [N>=1]), count (g = N, no cap), clip<C> (g=min(C,N)), mod3 (g = N mod 3)

Inverse problem under ORDER COLLAPSE: choose writer set S with per-port count N_p in A_p (allowed-count set) and the
forced unaries (non-writer must be a no-op at the end state).  For lived monotone rules non-writers can be moved to
the end WLOG, so these constraints are necessary; sufficiency (existence of a lived order) is the collapse assumption,
checked per instance by an order search (`find_order`)."""
import random

def make_rules():
    R = []
    for k in (2, 3, 4):
        for C in (1, 2, 3):
            for t in range(1, 7):
                R.append(dict(fam='lived', guard=True, t=t, C=C, mode='clip', k=k))
            for t in (1, 2, 3):
                if t > C:      # t<=C allnone == clip (guard bites before saturation); keep only distinct ones
                    R.append(dict(fam='lived', guard=True, t=t, C=C, mode='allnone', k=k))
            R.append(dict(fam='lived', guard=False, t=None, C=C, mode='clip', k=k))
            R.append(dict(fam='lived', guard=False, t=None, C=C, mode='allnone', k=k))
        for dose in ('toggle', 'or', 'count', 'clip2', 'clip3', 'mod3'):
            R.append(dict(fam='free', dose=dose, k=k))
    for r in R:
        r['name'] = rname(r)
    return R

def rname(r):
    if r['fam'] == 'lived':
        g = f"G t={r['t']}" if r['guard'] else 'noG'
        return f"lived {g} C={r['C']} {r['mode']} k={r['k']}"
    return f"free {r['dose']} k={r['k']}"

def ingredients(r):
    """kernel-R ingredients: silence guard (a state-dependent veto of the whole write), forward-only, whole doses."""
    if r['fam'] != 'lived': return dict(guard=False, mono=True, whole=r['dose'] in ('count',))
    guard = r['guard'] and r['t'] <= r['k'] * r['C'] - 1 + 0  # guard can bite in principle
    # guard never bites if t > k*C - ... : lesson silent only when sum >= t; max sum is k*C
    guard = r['guard'] and r['t'] <= r['k'] * r['C']
    whole = (r['mode'] == 'allnone') or (r['guard'] and r['t'] <= r['C'])
    return dict(guard=guard, mono=True, whole=whole, satveto=(r['mode'] == 'allnone'))

# ---------------- simulation ----------------
def curriculum(n, m, k, rng):
    L = set()
    while len(L) < m:
        L.add(tuple(sorted(rng.sample(range(n), k))))
    L = list(L); rng.shuffle(L); return L

def step(r, g, T):
    C = r['C']
    if r['guard'] and sum(g[p] for p in T) >= r['t']: return False
    if r['mode'] == 'clip':
        w = False
        for p in T:
            if g[p] < C: g[p] += 1; w = True
        return w
    if any(g[p] >= C for p in T): return False
    for p in T: g[p] += 1
    return True

def simulate(r, n, order):
    g = [0] * n; S = []
    for T in order:
        if step(r, g, T): S.append(T)
    return g, S

def instance(r, n, c, rng):
    """returns sorted curriculum L, final g (list), planted writer index set."""
    L = curriculum(n, int(round(c * n)), r['k'], rng)
    if r['fam'] == 'lived':
        g, S = simulate(r, n, L)
    else:
        S = [T for T in L if rng.random() < r.get('rho', 0.5)]
        N = [0] * n
        for T in S:
            for p in T: N[p] += 1
        g = [free_val(r['dose'], x) for x in N]
    Ls = sorted(L); Sset = set(S)
    return Ls, g, [j for j, T in enumerate(Ls) if T in Sset]

def free_val(dose, x):
    return {'toggle': x % 2, 'or': int(x >= 1), 'count': x, 'clip2': min(2, x), 'clip3': min(3, x), 'mod3': x % 3}[dose]

# ---------------- rule -> constraint map ----------------
def allowed(r, gp, d):
    """allowed writer-count set A_p (subset of 0..d) at a port of degree d with final value gp."""
    if r['fam'] == 'free':
        D = r['dose']
        if D == 'toggle': return {a for a in range(d + 1) if a % 2 == gp}
        if D == 'mod3': return {a for a in range(d + 1) if a % 3 == gp}
        if D == 'or': return {0} if gp == 0 else set(range(1, d + 1))
        if D == 'count': return {gp} & set(range(d + 1))
        Cc = int(D[-1]); return ({gp} if gp < Cc else set(range(Cc, d + 1))) & set(range(d + 1))
    C = r['C']
    whole = r['mode'] == 'allnone' or (r['guard'] and r['t'] <= C)
    if whole or gp < C: return {gp} & set(range(d + 1))
    return set(range(C, d + 1))

def forced_writer(r, g, T):
    """lived monotone rules: a non-writer must be a no-op at the final state; if not, T is a forced writer."""
    if r['fam'] != 'lived': return False
    C = r['C']
    if r['guard'] and sum(g[p] for p in T) >= r['t']: return False
    if r['mode'] == 'clip': return not all(g[p] >= C for p in T)
    return not any(g[p] >= C for p in T)

def constraints(r, n, L, g):
    """returns inc (port -> lesson idx list), A (port -> allowed set), fixed (lesson idx -> 0/1) after
    rule-forced unaries plus trivial propagation (ports whose residual set is {0} or {d'})."""
    inc = [[] for _ in range(n)]
    for j, T in enumerate(L):
        for p in T: inc[p].append(j)
    A = [allowed(r, g[p], len(inc[p])) for p in range(n)]
    fixed = {}
    for j, T in enumerate(L):
        if forced_writer(r, g, T): fixed[j] = 1
    changed = True
    while changed:
        changed = False
        for p in range(n):
            if not inc[p]: continue
            un = [j for j in inc[p] if j not in fixed]
            if not un: continue
            f1 = sum(fixed[j] for j in inc[p] if j in fixed)
            res = {a - f1 for a in A[p] if 0 <= a - f1 <= len(un)}
            if res == {0}:
                for j in un: fixed[j] = 0
                changed = True
            elif res == {len(un)}:
                for j in un: fixed[j] = 1
                changed = True
    return inc, A, fixed

def residual_language(r, n, L, g, inc, A, fixed, dmax=6):
    """set of (frozenset residual allowed counts, arity) over unfixed variables, arity 1..dmax; plus constants seen."""
    out = {}
    for p in range(n):
        if not inc[p]: continue
        un = [j for j in inc[p] if j not in fixed]
        if not un: continue
        f1 = sum(fixed[j] for j in inc[p] if j in fixed)
        res = frozenset(a - f1 for a in A[p] if 0 <= a - f1 <= len(un))
        d = len(un)
        if len(res) == d + 1: continue  # trivial (all counts allowed)
        key = (res, d) if d <= dmax else ('big', res_shape(res, d))
        out[key] = out.get(key, 0) + 1
    consts = set(fixed.values())
    return out, consts

def res_shape(res, d):
    """coarse description of a high-arity symmetric relation."""
    s = sorted(res)
    if len(s) == 1: return f'exactly-{s[0]}'
    if s == list(range(s[0], d + 1)): return f'atleast-{s[0]}'
    if all((b - a) == 2 for a, b in zip(s, s[1:])): return f'parity{s[0] % 2}'
    if all((b - a) == 3 for a, b in zip(s, s[1:])): return f'mod3={s[0] % 3}'
    return 'other'

# ---------------- order search (collapse check) ----------------
def find_order(r, n, L, g, S, rng, restarts=30):
    """lived rules: find an order of writers S (each erroring and effective at its time), then non-writers; verify."""
    if r['fam'] == 'free':
        N = [0] * n
        for j in S:
            for p in L[j]: N[p] += 1
        return [free_val(r['dose'], x) for x in N] == g
    Sset = set(S); rest = [L[j] for j in range(len(L)) if j not in Sset]
    for it in range(restarts):
        gg = [0] * n; rem = list(S); order = []
        ok = True
        while rem:
            cand = []
            for j in rem:
                T = L[j]
                if r['guard'] and sum(gg[p] for p in T) >= r['t']: continue
                if r['mode'] == 'allnone' and any(gg[p] >= r['C'] for p in T): continue
                if r['mode'] == 'clip' and all(gg[p] >= r['C'] for p in T): continue
                cand.append(j)
            if not cand: ok = False; break
            if it == 0:
                key = lambda j: (sum(gg[p] for p in L[j]), j)
            else:
                key = lambda j: (sum(gg[p] for p in L[j]) + rng.random() * (1 + it / 10), )
            # prefer the lesson whose ports are closest to their targets being exhausted last: smallest current sum
            j = min(cand, key=key)
            T = L[j]; rem.remove(j); order.append(T)
            step(r, gg, T)
        if not ok: continue
        gfin, _ = simulate(r, n, order + rest)
        if gfin == g: return True
    return False
