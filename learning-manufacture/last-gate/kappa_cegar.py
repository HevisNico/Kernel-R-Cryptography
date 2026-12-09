# Exact kappa1(C) = min |S| with S not inside any packing union, by CEGAR: MaxSAT (RC2) hitting set + SAT coverage.
import os
import sys, random, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cover import Cover
from reg import regular
from pysat.examples.rc2 import RC2
from pysat.formula import WCNF
def kappa1(n, C, rng, tmax=120):
    cv = Cover(n, C); t0 = time.time()
    if cv.coverable(range(n)) is not None: return None, 0, 'cover'
    w = WCNF()
    for v in range(n): w.append([-(v + 1)], weight=1)
    it = 0
    while True:
        it += 1
        rc2 = RC2(w, solver='g4'); mod = rc2.compute(); rc2.delete()
        S = [v for v in range(n) if mod[v] > 0]
        P = cv.coverable(S)
        if P is None: return len(S), it, S
        for _ in range(3):  # add several maximal extensions per counterexample
            _, u = cv.maximal(P, rng); w.append([v + 1 for v in range(n) if v not in u])
        if time.time() - t0 > tmax: return -len(S), it, 'timeout(lower bound)'
if __name__ == '__main__':
    n, d, trials, seed = map(int, sys.argv[1:5]); tmax = float(sys.argv[5]) if len(sys.argv) > 5 else 120
    rng = random.Random(seed)
    for _ in range(trials):
        C = regular(n, d, rng); t = time.time(); k, it, S = kappa1(n, C, rng, tmax)
        if k is None: print(f'n={n} d={d}: exact cover, skip', flush=True); continue
        print(f'n={n} d={d}: kappa1={k} iters={it} time={time.time()-t:.1f}s S={S if isinstance(S,str) else sorted(S)}', flush=True)
