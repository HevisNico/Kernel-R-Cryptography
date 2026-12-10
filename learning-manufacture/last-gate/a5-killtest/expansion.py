# [V] Minimum nonempty S with no unique-neighbour constraint (every constraint meets S in 0 or >=2 vertices)
# in random d-regular 3-uniform hypergraphs. By the switch lemma, this is the minimum number of variables
# changed by ANY switch of the whole curriculum.
import random, sys, time, json
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
def regular_hypergraph(n, d, rng):
    assert (n * d) % 3 == 0
    while True:
        stubs = [v for v in range(n) for _ in range(d)]; rng.shuffle(stubs)
        E = [tuple(sorted(stubs[3*i:3*i+3])) for i in range(n*d//3)]
        if all(len(set(e)) == 3 for e in E) and len(set(E)) == len(E): return E
def min_S(n, E, tlimit=120):
    t0 = time.time()
    base = []
    for (a, b, c) in E:
        base += [[-(a+1), b+1, c+1], [-(b+1), a+1, c+1], [-(c+1), a+1, b+1]]
    base.append([v+1 for v in range(n)])
    lo, hi = 1, n  # S = all works
    best = n
    k = 2
    # increasing search on k (small S expected to be infeasible); stop at first feasible or time out
    while k <= n:
        card = CardEnc.atmost(lits=[v+1 for v in range(n)], bound=k, top_id=n, encoding=EncType.seqcounter)
        with Cadical153(bootstrap_with=base + card.clauses) as s:
            if s.solve():
                return k, time.time() - t0, True
        if time.time() - t0 > tlimit: return k, time.time() - t0, False  # min > k (lower bound only)
        k = k + max(1, k // 4)
    return n, time.time() - t0, True
if __name__ == "__main__":
  rng = random.Random(1)
  res = []
  for d in (3, 4, 5):
      for n in (30, 45, 60, 90, 120):
          if (n * d) % 3: continue
          for rep in range(3):
              E = regular_hypergraph(n, d, rng)
              k, t, exact = min_S(n, E)
              r = dict(d=d, n=n, rep=rep, bound=k, exact=exact, secs=round(t, 1))
              res.append(r); print(r, flush=True)
  json.dump(res, open('logs/expansion.json', 'w'))
