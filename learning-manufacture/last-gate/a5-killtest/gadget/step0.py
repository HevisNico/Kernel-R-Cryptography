"""Step 0 [V]: literal learner on the A5 gadget (the encoding with c_j), tiny sizes.
Checks, on the input cube D:
  (1) exact covers of s_b \\ H  <->  solutions of {x_u x_v x_w = b_j} (bijection, via cover_of);
  (2) literal learner: cover lessons first, then every other lesson -> final state = s_b, writers = cover,
      every lesson blocked at the end (Lived = Reach on D), including a random sample of Con lessons with other
      selectors (unrestricted curriculum);
  (3) random orders over the restricted curriculum: final state is always H + a disjoint union of the writers,
      and an unsolvable b is never reached."""
import sys, random, json, itertools, time
sys.path.insert(0, '.')
from a5lib import *

def solutions(n, W, b):
    """all solutions by backtracking with propagation"""
    occ = [[] for _ in range(n)]
    for j, w in enumerate(W):
        for v in w: occ[v].append(j)
    out = []
    x = [-1] * n
    def prop(stack):
        while stack:
            v = stack.pop()
            for j in occ[v]:
                w = W[j]; known = [x[t] >= 0 for t in w]
                if sum(known) == 3:
                    if prod3(*(x[t] for t in w)) != b[j]: return False
                elif sum(known) == 2:
                    pos = known.index(False); o = [w[q] for q in range(3) if q != pos]
                    val = solve3(pos, (x[o[0]], x[o[1]]), b[j])
                    x[w[pos]] = val; trail.append(w[pos]); stack.append(w[pos])
        return True
    def rec():
        free = [v for v in range(n) if x[v] < 0]
        if not free: out.append(tuple(x)); return
        v = free[0]
        for g in range(G):
            mark = len(trail); x[v] = g; trail.append(v)
            if prop([v]): rec()
            while len(trail) > mark: x[trail.pop()] = -1
    trail = []
    rec()
    return out

rng = random.Random(15)
log = open('logs/step0_run1.log', 'w')
# (first run, killed at n6 d2 = 3600 covers per state: K4 lines identical)
def say(*a):
    s = ' '.join(str(t) for t in a); print(s, flush=True); log.write(s + '\n'); log.flush()

instances = [('K4 all triples', 4, [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]),
             ('n6 d3', 6, regular(6, 3, rng)),
             ('n9 d3', 9, regular(9, 3, rng)),
             ('n12 d4', 12, regular(12, 4, rng))]
tot = dict(states=0, cover_mismatch=0, learner_mismatch=0, lived_fail=0, random_orders=0, order_violation=0, unsolv_reached=0)
t0 = time.time()
for name, n, W in instances:
    m = len(W)
    for trial in range(6):
        if trial < 3:
            x = [rng.randrange(G) for _ in range(n)]; b = phi(W, x); kind = 'planted'
        else:
            b = [rng.randrange(G) for _ in range(m)]; kind = 'random'
        sols = solutions(n, W, b)
        K = Gadget(n, W, restrict_b=b)
        s = K.D_state(b); hub = set(K.hub)
        U = frozenset(s - hub); sets = [frozenset(L - hub) for L in K.lessons]
        covers = exact_covers(U, sets)
        covset = set(frozenset(c) for c in covers)
        ok_bij = len(covers) == len(sols) and all(frozenset(K.cover_of(list(xx))) in covset for xx in sols)
        tot['states'] += 1; tot['cover_mismatch'] += (not ok_bij)
        # (2) literal learner along each cover (at most 50 covers)
        sample_other = []
        for _ in range(2000):   # Con lessons with any selector, outside the restricted list
            j = rng.randrange(m); a = tuple(rng.randrange(G) for _ in range(3)); u, v, w = W[j]
            L = set(K.hub) | {K.ports[('c', j)], K.ports[('e', u, j, a[0])], K.ports[('e', v, j, a[1])],
                              K.ports[('e', w, j, a[2])], ('sel', j, prod3(*a))}
            sample_other.append(frozenset(L))
        for c in covers[:50]:
            order = list(c) + [i for i in range(len(K.lessons)) if i not in set(c)]
            fin, wr = learn(K.lessons, order, t=len(K.hub) + 1)
            if fin != s or sorted(wr) != sorted(c): tot['learner_mismatch'] += 1
            if not blocked_all(K.lessons, fin, len(K.hub) + 1): tot['lived_fail'] += 1
            # unrestricted Con lessons with other selector: their selector port is absent from s but c_j is set
            if not all(len(L & fin) >= len(K.hub) + 1 for L in sample_other): tot['lived_fail'] += 1
        # (3) random orders
        for _ in range(100):
            order = rng.sample(range(len(K.lessons)), len(K.lessons))
            fin, wr = learn(K.lessons, order, t=len(K.hub) + 1)
            tot['random_orders'] += 1
            parts = [K.lessons[i] - hub for i in wr]
            disjoint = sum(len(p) for p in parts) == len(set().union(*parts))
            if fin != frozenset(hub.union(*parts)) or not disjoint: tot['order_violation'] += 1
            if not sols and fin == s: tot['unsolv_reached'] += 1
        say(name, kind, 'm=%d' % m, 'solutions=%d' % len(sols), 'covers=%d' % len(covers), 'bijection=%s' % ok_bij,
            'lessons=%d' % len(K.lessons), 'ports=%d' % K.N, '%.0fs' % (time.time() - t0))
say('TOTAL', json.dumps(tot))
