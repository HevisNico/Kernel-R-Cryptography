# Sanity check of the Key Lemma (round 8): a minimal (IN,OUT)-uncoverable port set G
#  (a) misses U(IN), (b) violates the peel condition, (c) satisfies
#      7|F| - 4|N(F)| >= sum_{u in G}(a(u)-4) + |F_2|,  F = available lessons touching G.
import sys, random
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from reg import regular
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def build(n, C):
    inc = [[] for _ in range(n)]
    for j, t in enumerate(C):
        for v in t: inc[v].append(j)
    m = len(C); s = Solver(name='cadical153'); top = m + n
    sel = [m + 1 + v for v in range(n)]
    for v in range(n):
        for cl in CardEnc.atmost(lits=[j+1 for j in inc[v]], bound=1, top_id=top, encoding=EncType.pairwise).clauses:
            s.add_clause(cl)
        s.add_clause([-sel[v]] + [j+1 for j in inc[v]])
    return inc, s, sel

def cov(s, sel, S, IN, OUT):
    return s.solve(assumptions=[sel[v] for v in S] + [j+1 for j in IN] + [-(j+1) for j in OUT])

def check(n, d, trials, seed):
    rng = random.Random(seed); st = dict(unc=0, a=0, b=0, c=0, expfail=0, maxG=0, Gs=[])
    for _ in range(trials):
        C = regular(n, d, rng); m = len(C); inc, s, sel = build(n, C)
        # random IN packing of size k1, random OUT of size k2
        k1, k2 = rng.randint(0, 2), rng.randint(0, 4)
        IN, used = [], set()
        for j in rng.sample(range(m), m):
            if len(IN) >= k1: break
            if not (set(C[j]) & used): IN.append(j); used |= set(C[j])
        OUT = [j for j in rng.sample(range(m), k2) if j not in IN]
        S = list(range(n)); rng.shuffle(S)
        if cov(s, sel, S, IN, OUT): continue
        st['unc'] += 1
        G = list(S)
        for v in list(G):                      # shrink to an inclusion-minimal uncoverable set
            H = [x for x in G if x != v]
            if not cov(s, sel, H, IN, OUT): G = H
        Gs = set(G); U = set().union(*[set(C[j]) for j in IN]) if IN else set(); OUTs = set(OUT)
        st['a'] += not (Gs & U)
        avail = lambda L: (L not in OUTs) and not (set(C[L]) & U)
        F = sorted({L for u in G for L in inc[u] if avail(L)})
        a = {u: sum(1 for L in inc[u] if avail(L)) for u in G}
        def NH(J):
            return set().union(*[set(C[L]) for L in F if set(C[L]) & J]) if J else set()
        viol = all((set(C[L]) - {u}) & NH(Gs - {u}) for u in G for L in inc[u] if avail(L))
        st['b'] += viol
        NF = set().union(*[set(C[L]) for L in F]) if F else set()
        F2 = sum(1 for L in F if len(set(C[L]) & Gs) >= 2)
        lhs = 7*len(F) - 4*len(NF); rhs = sum(a[u]-4 for u in G) + F2
        st['c'] += (lhs >= rhs); st['expfail'] += (len(F) == 0 or 7*len(F) >= 4*len(NF))
        st['maxG'] = max(st['maxG'], len(G)); st['Gs'].append(len(G))
    st['Gs'] = (min(st['Gs']), sorted(st['Gs'])[len(st['Gs'])//2], max(st['Gs'])) if st['Gs'] else None
    return st

if __name__ == '__main__':
    for n, d in [(15, 4), (18, 4), (24, 4), (30, 4), (18, 5), (24, 5), (30, 5), (36, 5)]:
        print(n, d, check(n, d, 60, 1000 + n + d), flush=True)
