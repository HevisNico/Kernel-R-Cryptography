"""C0: the order-free solver equals brute force over all orders, for every law variant.
C1: closed-form characterisations: lived_iff (t<=C, degeneracy), Lemma R (C=1), trivial regimes.
"""
import random, itertools, sys
from collections import Counter
from law import *

rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)


def rand_inst(n, m, kmax, kmin=1):
    return [tuple(sorted(rng.sample(range(n), rng.randint(kmin, kmax)))) for _ in range(m)]


def degenerate(c, S, t):
    """(t-1)-degeneracy of the co-port multigraph of S (independent of the law code)."""
    S = list(S)
    while S:
        for j, i in enumerate(S):
            deg = sum(len(set(c[i]) & set(c[u])) for u in S if u is not i and True) - 0
            deg = sum(len(set(c[i]) & set(c[S[q]])) for q in range(len(S)) if q != j)
            if deg < t:
                S.pop(j); break
        else:
            return False
    return True


def lived_iff_set(n, c, t, C):
    out = set()
    m = len(c)
    for r in range(m + 1):
        for S in itertools.combinations(range(m), r):
            g = [0] * n
            for i in S:
                for p in c[i]:
                    g[p] += 1
            if max(g, default=0) > C:
                continue
            g = tuple(g)
            if any(sum(g[p] for p in c[i]) < t for i in range(m) if i not in S):
                continue
            if degenerate(c, S, t):
                out.add(g)
    return out


def berge_ok(fam, t):
    """Lemma R (ii) general t: sequenceable so each meets earlier union in <= t-1 ports (greedy reverse peel)."""
    fam = list(fam)
    while fam:
        for j, L in enumerate(fam):
            others = set().union(*[set(fam[q]) for q in range(len(fam)) if q != j]) if len(fam) > 1 else set()
            if len(set(L) & others) <= t - 1:
                fam.pop(j); break
        else:
            return False
    return True


def lemmaR_set(n, c, t):
    out = set()
    m = len(c)
    ports = sorted(set().union(*map(set, c))) if c else []
    for r in range(len(ports) + 1):
        for W in itertools.combinations(ports, r):
            W = set(W)
            if any(not set(L) <= W and len(set(L) & W) < t for L in c):
                continue
            inside = [L for L in c if set(L) <= W]
            ok = False
            for rr in range(len(inside) + 1):
                for P in itertools.combinations(inside, rr):
                    if set().union(*map(set, P)) if P else set() == W:
                        pass
                    U = set().union(*map(set, P)) if P else set()
                    if U == W and berge_ok(P, t):
                        ok = True; break
                if ok: break
            if ok:
                out.add(tuple(1 if p in W else 0 for p in range(n)))
    return out


stats = Counter()
laws = []
for guard in ('sum', 'max', 'veto', 'none'):
    for t in (1, 2, 3, 4):
        for C in (1, 2, 3):
            for d in (1, 2):
                if guard in ('veto', 'none') and t > 1:
                    continue
                laws.append((t, C, d, guard))

for trial in range(int(sys.argv[2]) if len(sys.argv) > 2 else 60):
    n = rng.randint(3, 6); m = rng.randint(2, 6); kmax = rng.randint(2, 4)
    c = rand_inst(n, m, min(kmax, n))
    for law in laws:
        a = finals_perm(law, n, c); b = finals_dp(law, n, c)
        stats[('C0 dp==perm', a == b)] += 1
        t, C, d, guard = law
        if guard == 'sum' and d == 1 and t <= C:
            stats[('C1 lived_iff (t<=C)', a == lived_iff_set(n, c, t, C))] += 1
        if guard == 'sum' and d == 1 and C == 1:
            stats[('C1 lemmaR (C=1)', a == lemmaR_set(n, c, t))] += 1
        k = max(len(T) for T in c)
        if guard == 'sum' and (t >= k * C or (C == 1 and k <= t)):
            stats[('C1 trivial regime t>=kC or (C=1,k<=t): unique final', a == {state_of(law, n, c, range(m))})] += 1
        if guard == 'none':
            stats[('C1 unguarded: unique final', a == {state_of(law, n, c, range(m))})] += 1
        if guard == 'sum' and d >= C:
            # dose saturates in one write: equals C=1 law with t' = ceil(t/C), state scaled by C
            law1 = (-(-t // C), 1, 1, 'sum')
            b1 = {tuple(C * x for x in g) for g in finals_dp(law1, n, c)}
            stats[('C1 dose>=C  ==  (ceil(t/C),1,1)', a == b1)] += 1
        if guard == 'sum' and C % d == 0 and d > 1:
            law1 = (-(-t // d), C // d, 1, 'sum')
            b1 = {tuple(d * x for x in g) for g in finals_dp(law1, n, c)}
            stats[('C1 d|C  ==  (ceil(t/d),C/d,1)', a == b1)] += 1
        if guard == 'max' and t <= C:
            law1 = (1, min(t, C), d, 'veto')
            stats[('C1 max-guard == veto at cap min(t,C) (d=1)', d != 1 or a == finals_dp(law1, n, c))] += 1

for k in sorted(stats, key=str):
    print(k, stats[k])
bad = [k for k in stats if k[1] is False]
print('ALL PASS' if not bad else 'FAILURES: %s' % bad)
