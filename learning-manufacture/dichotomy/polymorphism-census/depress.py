"""Rules with erasure (outside the writer-CSP class: final state is not a function of the writer multiset).
DEP1 signed overwrite (no guard, C=1): each lesson has a public sign; + sets its ports to 1, - sets them to 0.
      Inverse by reverse peeling (Horn least fixpoint): a lesson can be placed last among the remaining ones if
      every port it disagrees with is already 'freed' (touched by a lesson placed later). Greedy is complete.
DEP2 guarded t=1 with deterministic reset (C=1): lesson writes (ports -> 1) iff all ports 0; otherwise it fires
      and resets all its ports to 0 (the q=1 limit of M1's depression).
For DEP2 we report the random-order hit rate (fraction of uniformly random orders of the published curriculum that
reproduce the final state) and a greedy backward search. Curricula published sorted."""
import random, sys, statistics as st, time
from rules import curriculum

def sim_signed(n, order, sign):
    g = [0] * n
    for T in order:
        for p in T: g[p] = sign[T]
    return g

def peel(n, L, sign, g):
    """reverse peeling; returns lived order or None. O(m k) with queues (here simple O(m^2 k) loop for clarity)."""
    freed = [False] * n; rem = set(range(len(L))); rev = []
    touched = [False] * n
    for T in L:
        for p in T: touched[p] = True
    if any(g[p] != 0 for p in range(n) if not touched[p]): return None
    changed = True
    while rem and changed:
        changed = False
        for j in list(rem):
            T = L[j]
            if all(freed[p] or g[p] == sign[T] for p in T):
                rem.discard(j); rev.append(T); changed = True
                for p in T: freed[p] = True
    if rem: return None
    return rev[::-1]

def sim_reset(n, order):
    g = [0] * n
    for T in order:
        if all(g[p] == 0 for p in T):
            for p in T: g[p] = 1
        else:
            for p in T: g[p] = 0
    return g

if __name__ == '__main__':
    out = []
    for k in (2, 3, 4):
        for n in (60, 120, 240, 960):
            ok = 0; ts = []
            for rep in range(5):
                rng = random.Random(1000 * n + rep + 7 * k)
                L = curriculum(n, int(12 / k * n), k, rng)
                sign = {T: rng.choice((0, 1)) for T in L}
                g = sim_signed(n, L, sign)
                Ls = sorted(L)
                t0 = time.time(); o = peel(n, Ls, sign, g); ts.append(time.time() - t0)
                ok += (o is not None and sim_signed(n, o, sign) == g)
            print(f'DEP1 signed overwrite k={k} n={n}: peeling recovered+verified {ok}/5, median time {st.median(ts):.4f}s', flush=True)
    for k in (3,):
        for n in (60, 120, 240):
            hits = []; distinct = []
            for rep in range(5):
                rng = random.Random(99 * n + rep)
                L = curriculum(n, int(12 / k * n), k, rng)
                g = sim_reset(n, L)
                Ls = sorted(L); h = 0; seen = set()
                for _ in range(200):
                    o = Ls[:]; rng.shuffle(o); g2 = sim_reset(n, o); h += (g2 == g); seen.add(tuple(g2))
                hits.append(h / 200); distinct.append(len(seen))
            print(f'DEP2 guarded reset k={k} n={n}: random-order hit rate median {st.median(hits):.3f}, distinct finals/200 median {st.median(distinct)}', flush=True)
