"""Exact box certificate of a learning cell's discrete system for an arbitrary lesson family (all lesson words over it).
Same rules as ../wide-box/m2search.check: levels min(g0 e^{k d}, C) with exact extremes (monotone in g0, C, kz, m_error,
m_ready), G* extremes from law; every reachable (state, S) must have a box-constant outcome with per-device margin MU
(silent: G_hi <= G*min/(1+MU); fire: G_lo >= G*max(1+MU)); every write must have a box-deterministic cap status.
Returns the reachable discrete system (states, step table, fire table) or None."""
import math, itertools
from law import gstar_range, d_range, MU
class Sys:
    pass
def certify_cell(e, g0, C, family, kmax=8):
    n = len(g0); dmin, dmax = d_range(e); glo, ghi = gstar_range(e); Slo, Shi = glo/(1+MU), ghi*(1+MU)
    def rng(i, k):
        return (min(g0[i]*(1-e)*math.exp(k*dmin), C[i]*(1-e)), min(g0[i]*(1+e)*math.exp(k*dmax), C[i]*(1+e)))
    def capped(i, k):
        if g0[i]*(1-e)*math.exp(k*dmin) >= C[i]*(1+e): return True
        if g0[i]*(1+e)*math.exp(k*dmax) < C[i]*(1-e): return False
        return None
    out = {}; step = {}; marg = dict(sil=1e9, fire=1e9); Gfire = []
    def outcome(k, S):
        lo = sum(rng(i, k[i])[0] for i in S); hi = sum(rng(i, k[i])[1] for i in S)
        if hi <= Slo: marg['sil'] = min(marg['sil'], glo/hi - 1); return 0, lo, hi
        if lo >= Shi: marg['fire'] = min(marg['fire'], lo/ghi - 1); return 1, lo, hi
        return None, lo, hi
    for i in range(n):
        if capped(i, 0) is None: return None
    k0 = tuple([0]*n); seen = {k0}; st = [k0]
    while st:
        k = st.pop()
        for S in family:
            o, lo, hi = outcome(k, S)
            if o is None: return None
            out[(k, S)] = o
            if o == 1: Gfire.append((lo, hi)); step[(k, S)] = k; continue
            k2 = list(k)
            for i in S:
                c = capped(i, k[i])
                if c is None: return None
                if not c: k2[i] = k[i] + 1
            k2 = tuple(k2); step[(k, S)] = k2
            if max(k2) > kmax: return None
            if k2 not in seen: seen.add(k2); st.append(k2)
    s = Sys(); s.states = seen; s.out = out; s.step = step; s.marg = marg; s.Gfire = Gfire; s.family = family
    s.run = lambda k, word: _run(s, k, word)
    return s
def _run(s, k, word):
    fires = []
    for S in word:
        fires.append(s.out[(k, S)]); k = s.step[(k, S)]
    return k, fires
def is_race(s, x, y, k=None):
    """Universal.Race at state k: after x, every word over {x,y} leaves y blocked (y fires, state frozen), and vice versa;
    the two frozen states differ."""
    k = k or tuple([0]*len(next(iter(s.states))))
    if s.out[(k, x)] != 0 or s.out[(k, y)] != 0: return False
    kx = s.step[(k, x)]; ky = s.step[(k, y)]
    ok = all(s.out[(kx, z)] == 1 for z in (x, y)) and all(s.out[(ky, z)] == 1 for z in (x, y))
    return ok and kx != ky and s.step[(kx, y)] != s.step[(ky, x)]
def readout_counts(s, k, S, maxn=8):
    """number of silent presentations of S before the first FIRE, starting at k (a destructive readout)."""
    c = 0
    while s.out[(k, S)] == 0 and c < maxn: k = s.step[(k, S)]; c += 1
    return c
