# [V] as expansion.py, with a conflict budget per SAT call (Glucose4); reports min|S| interval.
import random, json, time
from pysat.solvers import Glucose4
from pysat.card import CardEnc, EncType
from expansion import regular_hypergraph
def min_S(n, E, budget=200000):
    base = []
    for (a, b, c) in E:
        base += [[-(a+1), b+1, c+1], [-(b+1), a+1, c+1], [-(c+1), a+1, b+1]]
    base.append([v+1 for v in range(n)])
    prev, k = 1, 2
    while k <= n:
        card = CardEnc.atmost(lits=[v+1 for v in range(n)], bound=k, top_id=n, encoding=EncType.seqcounter)
        s = Glucose4(bootstrap_with=base + card.clauses); s.conf_budget(budget)
        r = s.solve_limited(); s.delete()
        if r is True: return (prev + 1, k)          # min in (prev, k]
        if r is None: return (prev + 1, None)        # budget exceeded: only min > prev known
        prev, k = k, k + max(1, k // 4)
    return (prev + 1, n)
rng = random.Random(2)
res = []
for d in (3, 4, 5):
    for n in (30, 45, 60, 90):
        if (n * d) % 3: continue
        for rep in range(4):
            E = regular_hypergraph(n, d, rng); t = time.time()
            lo, hi = min_S(n, E)
            r = dict(d=d, n=n, rep=rep, min_ge=lo, min_le=hi, secs=round(time.time()-t, 1)); res.append(r); print(r, flush=True)
json.dump(res, open('logs/expansion2.json', 'w'))
