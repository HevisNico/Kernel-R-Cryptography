"""M2 (per-device margin, relative 1/8000 to the device's own G*) for learning cells with ALL subsets
of the cell's n ports presentable and all lesson words admissible.  Random design search per eps.
Exact box extremes: each level min(g0 e^{k d}, C) is monotone in g0, C, kz, m_error, m_ready; G* in law.
Requirements: every reachable (state, subset) has a box-constant outcome with margin MU; cap contact is
box-deterministic at every level from which a further dose can be written (so the dose count is integer); every port matters
(some reachable lesson dosing port i flips a subset containing i from silent to fire)."""
import sys, math, itertools, numpy as np
from law import gstar_range, d_range, MU
def check(e, g0, C, n, pair=False):
    dmin, dmax = d_range(e); glo, ghi = gstar_range(e); Slo, Shi = glo/(1+MU), ghi*(1+MU)
    def rng(i, k):
        return (min(g0[i]*(1-e)*math.exp(k*dmin), C[i]*(1-e)), min(g0[i]*(1+e)*math.exp(k*dmax), C[i]*(1+e)))
    def capped(i, k):   # True surely capped, False surely not, None ambiguous
        if g0[i]*(1-e)*math.exp(k*dmin) >= C[i]*(1+e): return True
        if g0[i]*(1+e)*math.exp(k*dmax) < C[i]*(1-e): return False
        return None
    subsets = [S for m in range(1, n+1) for S in itertools.combinations(range(n), m)]
    memo = {}
    def outcome(k, S):
        key = (k, S)
        if key not in memo:
            lo = sum(rng(i, k[i])[0] for i in S); hi = sum(rng(i, k[i])[1] for i in S)
            memo[key] = 0 if hi <= Slo else (1 if lo >= Shi else None)
        return memo[key]
    for i in range(n):
        if capped(i, 0) is None: return None
    k0 = tuple([0]*n); seen = {k0}; stack = [k0]; matters = [False]*n; Gmax = 0; pairlearn = False
    while stack:
        k = stack.pop()
        for S in subsets:
            o = outcome(k, S)
            if o is None: return None
            if o == 1 and len(S) >= 2 and outcome(k0, S) == 0: pairlearn = True
            if o == 0:
                k2 = list(k)
                for i in S:
                    c = capped(i, k[i])
                    if c is None: return None
                    if not c:
                        k2[i] = k[i]+1
                k2 = tuple(k2)
                if k2 != k:
                    for S2 in subsets:
                        if outcome(k, S2) == 0 and outcome(k2, S2) == 1:
                            for i in S:
                                if i in S2 and k2[i] != k[i]: matters[i] = True
                if k2 not in seen:
                    if len(seen) > 400: return None
                    seen.add(k2); stack.append(k2)
            else:
                Gmax = max(Gmax, sum(rng(i, k[i])[1] for i in S))
    if not all(matters): return None
    if pair and not pairlearn: return None
    return dict(states=len(seen), Gmax_box=round(Gmax, 3))
if __name__ == "__main__":
    rng_ = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0); N = 60000
    PAIR = len(sys.argv) > 2
    for n in ([2, 3] if PAIR else [1, 2, 3]):
        for e in [0.0, 0.003, 0.005, 0.01, 0.015, 0.02, 0.025, 0.03, 0.04, 0.05, 0.06, 0.07, 0.08]:
            found = None
            for t in range(N):
                g0 = np.exp(rng_.uniform(math.log(0.03), math.log(2.0), n))
                C = g0*np.exp(rng_.uniform(0, 5.0, n))
                r = check(e, list(g0), list(C), n, PAIR)
                if r: found = (list(np.round(g0, 4)), list(np.round(C, 4)), r); break
            print(f"n={n} eps={e}: {'feasible ' + str(found) if found else 'none found in %d' % N}", flush=True)
            if not found: break
