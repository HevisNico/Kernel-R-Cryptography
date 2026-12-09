# Larger n: random-order survival, greedy hole-chasing + shrink, and shrink starting from all ports (5 restarts).
import os
import sys, random, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cover import Cover
from reg import regular
from prover_sim import random_order, greedy, shrink
n, d, trials, seed = map(int, sys.argv[1:5]); rng = random.Random(seed)
for _ in range(trials):
    C = regular(n, d, rng); cv = Cover(n, C); t = time.time()
    r = [random_order(cv, n, rng) for _ in range(3)]
    if r[0] is None: print(f'n={n} d={d}: exact cover', flush=True); continue
    g = min(len(shrink(cv, greedy(cv, n, C, rng), rng)) for _ in range(2))
    v = min(len(shrink(cv, list(range(n)), rng)) for _ in range(3))
    print(f'n={n} d={d}: random-order {sorted(r)}  greedy+shrink {g}  shrink-from-all {v}  min/n={min(g,v)/n:.2f} ({time.time()-t:.0f}s)', flush=True)
