# [V] Guess-and-propagate attack on x*y*z=b systems: knowing 2 variables of a constraint fixes the 3rd.
# Greedy seed set until closure = all variables; attack cost ~ 60^{seed}. Random d-regular 3-uniform H.
import random, sys
sys.path.insert(0, '.')
from expansion import regular_hypergraph
def closure(n, E, inc, seed):
    known = [False]*n; cnt = [0]*len(E); stack = list(seed)
    for v in seed: known[v] = True
    tot = len(seed)
    while stack:
        v = stack.pop()
        for ei in inc[v]:
            cnt[ei] += 1
            if cnt[ei] == 2:
                for w in E[ei]:
                    if not known[w]:
                        known[w] = True; tot += 1; stack.append(w)
    return tot
def greedy(n, E, rng, samples=40):
    inc = [[] for _ in range(n)]
    for i, e in enumerate(E):
        for v in e: inc[v].append(i)
    seed = []
    while closure(n, E, inc, seed) < n:
        cand = rng.sample(range(n), min(samples, n))
        best = max(cand, key=lambda v: closure(n, E, inc, seed + [v]))
        seed.append(best)
    return len(seed)
if __name__ == '__main__':
    rng = random.Random(7)
    for d in (3, 4, 5, 6):
        for n in (150, 300, 600):
            if (n*d) % 3: continue
            ks = [greedy(n, regular_hypergraph(n, d, rng), rng) for _ in range(2)]
            print(f'd={d} n={n}: greedy seed sizes {ks}  fraction {[round(k/n,3) for k in ks]}', flush=True)
