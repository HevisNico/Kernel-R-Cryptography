# All-ones Delayer (answer 1 always; survives while the queried set S is coverable by a packing) against Provers:
#  random order (binary search on the prefix), and greedy hole-chasing (add the most constrained hole of the current
#  covering packing) followed by shrinking to an inclusion-minimal uncoverable set.  Upper bounds on kappa1.
import os
import sys, random, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cover import Cover
from reg import regular
def random_order(cv, n, rng):
    order = list(range(n)); rng.shuffle(order)
    if cv.coverable(order) is not None: return None
    lo, hi = 0, n                      # prefix lo coverable, prefix hi not
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if cv.coverable(order[:mid]) is not None: lo = mid
        else: hi = mid
    return hi
def greedy(cv, n, C, rng):
    S = []; inc = cv.inc
    while True:
        P = cv.coverable(S)
        if P is None: return S
        P, u = cv.maximal(P, rng)
        holes = [v for v in range(n) if v not in u and v not in S]
        if not holes: holes = [v for v in range(n) if v not in S]
        def free(v): return sum(1 for j in inc[v] if not (set(C[j - 1]) & (u - {v})))
        f = {v: free(v) for v in holes}; mn = min(f.values())
        S.append(rng.choice([v for v in holes if f[v] == mn]))
def shrink(cv, S, rng):
    S = list(S); rng.shuffle(S); i = 0
    while i < len(S):
        T = S[:i] + S[i + 1:]
        if cv.coverable(T) is None: S = T
        else: i += 1
    return S
if __name__ == '__main__':
    n, d, trials, seed = map(int, sys.argv[1:5]); rng = random.Random(seed)
    for _ in range(trials):
        C = regular(n, d, rng); cv = Cover(n, C); t = time.time()
        r = [random_order(cv, n, rng) for _ in range(5)]
        if r[0] is None: print(f'n={n} d={d}: exact cover', flush=True); continue
        best = None
        for _ in range(3):
            g = greedy(cv, n, C, rng); s = shrink(cv, g, rng)
            if best is None or len(s) < best[1]: best = (len(g), len(s))
        print(f'n={n} d={d}: random-order survival {sorted(r)}  greedy {best[0]} -> minimal {best[1]}  ({time.time()-t:.0f}s)', flush=True)
