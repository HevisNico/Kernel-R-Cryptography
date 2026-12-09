"""E7 [V]: guess-and-propagate. Propagation rule (latin): two known variables of a constraint fix the third
(same as unit propagation of the gadget's exact cover: Var(u,.), Var(v,.) fixed => a unique Con(j,a) fits).
Seed = set of variables to guess so that propagation fixes all n. Exhaustive guessing costs 60^|seed|.
Greedy upper bound: at each step, among K random unfixed candidates, guess the one whose closure fixes the most.
Also: random seed order (no choice). Reports seed/n."""
import sys, random, json, time
sys.path.insert(0, '.')
from a5lib import regular
from e4_core import make_linear

def closure(n, W, occ, known, add):
    known = set(known); stack = list(add)
    for v in add: known.add(v)
    while stack:
        v = stack.pop()
        for j in occ[v]:
            w = W[j]; unk = [u for u in w if u not in known]
            if len(unk) == 1:
                known.add(unk[0]); stack.append(unk[0])
    return known

def seed(n, W, rng, K):
    occ = [[] for _ in range(n)]
    for j, w in enumerate(W):
        for u in w: occ[u].append(j)
    known = set(); s = 0
    while len(known) < n:
        cand = rng.sample([v for v in range(n) if v not in known], min(K, n - len(known)))
        best = max(cand, key=lambda v: len(closure(n, W, occ, known, [v])))
        known = closure(n, W, occ, known, [best]); s += 1
    return s

if __name__ == '__main__':
    rng = random.Random(7)
    sizes = [int(a) for a in sys.argv[1].split(',')]; NT = int(sys.argv[2]); K = int(sys.argv[3])
    out = open('logs/e7_seed.jsonl', 'w'); t0 = time.time()
    for d in (4, 5):
        for n in sizes:
            g, r = [], []
            for t in range(NT):
                W = make_linear(regular(n, d, rng), rng)
                g.append(seed(n, W, rng, K)); r.append(seed(n, W, rng, 1))
            rec = dict(d=d, n=n, greedy=g, random_order=r, secs=round(time.time() - t0, 1))
            out.write(json.dumps(rec) + '\n'); out.flush()
            print(f"d={d} n={n}: greedy seed {g} (/n = {sum(g) / len(g) / n:.3f}), random-order seed {r} (/n = {sum(r) / len(r) / n:.3f})", flush=True)
