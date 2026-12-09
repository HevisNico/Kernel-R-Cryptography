"""E4: rigorous lower bounds on presence / absence certificates via peeling cores.
[P] Peeling lemma (latin): if a constraint of J has a variable u outside the fixed set F whose degree in J is 1,
removing it does not change which assignments of F extend to J (u can always be set to fit). Hence if J forces a
statement about the variables of F, the peeling core C of J w.r.t. F is nonempty, touches F, and every variable
outside F has degree 0 or >= 2 in C.  So
   min presence (or Var-absence) certificate for v  >=  core(v)  := min |C| : C touches v, deg_C(u) != 1 for u != v;
   min Con-absence certificate for j                >=  core(j) := same with F = vars(j), C not containing j
   (j itself is satisfied by the absent lesson's local assignment, so it can be dropped from any certificate).
[V] core(.) computed exactly by SAT (Glucose4, sequential counter, increasing bound) on random d-regular H."""
import sys, random, json, time
sys.path.insert(0, '.')
from a5lib import regular
from pysat.solvers import Glucose4
from pysat.card import CardEnc, EncType

def min_core(n, W, F, budget=300000, exclude=()):
    m = len(W); occ = [[] for _ in range(n)]
    for j, w in enumerate(W):
        for u in w: occ[u].append(j)
    c = lambda j: j + 1
    base = [[-c(j)] for j in exclude]
    for u in range(n):
        if u in F: continue
        js = occ[u]
        # deg != 1: for each j in js, c_j -> OR of the other c's
        for j in js: base.append([-c(j)] + [c(k) for k in js if k != j])
    base.append([c(j) for u in F for j in occ[u]])     # touches F
    lo, k = 0, 1
    while k <= m:
        card = CardEnc.atmost([c(j) for j in range(m)], bound=k, top_id=m, encoding=EncType.seqcounter)
        S = Glucose4(bootstrap_with=base + card.clauses); S.conf_budget(budget)
        r = S.solve_limited(); S.delete()
        if r is True:
            # binary search between lo+1 and k
            a, b = lo + 1, k
            while a < b:
                mid = (a + b) // 2
                card = CardEnc.atmost([c(j) for j in range(m)], bound=mid, top_id=m, encoding=EncType.seqcounter)
                S = Glucose4(bootstrap_with=base + card.clauses); S.conf_budget(budget); r2 = S.solve_limited(); S.delete()
                if r2 is True: b = mid
                elif r2 is False: a = mid + 1
                else: return (a, b)
            return (a, a)
        if r is None: return (lo + 1, None)
        lo, k = k, k + max(1, k // 3)
    return (lo + 1, m)

def collisions(W):
    cnt = {}
    for j, w in enumerate(W):
        for a in range(3):
            for b in range(a + 1, 3):
                cnt.setdefault(frozenset((w[a], w[b])), []).append(j)
    return [l for l in cnt.values() if len(l) > 1]

def make_linear(W, rng):
    """repair 2-overlaps by degree-preserving vertex swaps between edges (keeps d-regularity)."""
    W = [list(w) for w in W]
    for it in range(200000):
        bad = collisions([tuple(w) for w in W])
        if not bad: return [tuple(w) for w in W]
        j = rng.choice(rng.choice(bad)); k = rng.randrange(len(W)); a = rng.randrange(3); b = rng.randrange(3)
        if k == j or W[j][a] in W[k] or W[k][b] in W[j]: continue
        before = len(bad)
        W[j][a], W[k][b] = W[k][b], W[j][a]
        if len(collisions([tuple(w) for w in W])) > before: W[j][a], W[k][b] = W[k][b], W[j][a]
    raise RuntimeError('no linear repair')

if __name__ == '__main__':
    d = int(sys.argv[1]); sizes = [int(v) for v in sys.argv[2].split(',')]; NT = int(sys.argv[3])
    linear = len(sys.argv) > 4 and sys.argv[4] == 'linear'
    rng = random.Random(4000 + d)
    out = open('logs/e4_core_d%d%s.jsonl' % (d, '_lin' if linear else ''), 'a'); t0 = time.time()
    for n in sizes:
        for trial in range(NT):
            W = regular(n, d, rng)
            if linear: W = make_linear(W, rng)
            rec = dict(d=d, n=n, m=len(W), trial=trial, linear=linear)
            vs = rng.sample(range(n), 3); js = rng.sample(range(len(W)), 3)
            rec['core_var'] = [min_core(n, W, {v}) for v in vs]
            rec['core_con'] = [min_core(n, W, set(W[j]), exclude=(j,)) for j in js]
            rec['secs'] = round(time.time() - t0, 1)
            out.write(json.dumps(rec) + '\n'); out.flush(); print(rec, flush=True)
            if time.time() - t0 > 1400: sys.exit(0)
