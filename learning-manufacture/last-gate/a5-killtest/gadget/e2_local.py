"""E2 [V]: local statistics, message passing and local search on the A5 CSP (= Vecu on D).
 (a) exact: b_j is uniform and independent of x_v for every position; (x_u, x_v) | b_j uniform (pairwise uniform);
 (b) structure of random d-regular H: fraction of radius-1 tree balls; pairs of constraints sharing 2 variables;
 (c) BP from random initial messages: overlap of argmax marginals with the planted x; BP-guided decimation with
     unit propagation (success = satisfying assignment found);
 (d) min-conflicts local search on planted instances."""
import sys, random, json, time
sys.path.insert(0, '.')
from a5lib import *
import numpy as np

out = open('logs/e2_local.log', 'a')
def say(*a):
    s = ' '.join(str(t) for t in a); print(s, flush=True); out.write(s + '\n'); out.flush()
rng = random.Random(77); nrng = np.random.default_rng(77)
M = MUL.astype(np.int64); I = INV.astype(np.int64)
# tables: T[pos][b] is a 60x60 array giving the value at position pos from the two others (in order)
T = [[None] * G for _ in range(3)]
for bb in range(G):
    X = np.arange(G)[:, None]; Y = np.arange(G)[None, :]
    T[2][bb] = M[I[M[X, Y]], bb]                    # z = (xy)^-1 b    from (x, y)
    T[0][bb] = M[bb, I[M[X, Y]]]                    # x = b (yz)^-1    from (y, z)
    T[1][bb] = M[M[I[X], bb], I[Y]]                 # y = x^-1 b z^-1  from (x, z)

def part_a():
    ok1 = ok2 = True
    for bb in (0, 5, 40):
        for pos in range(3):
            # for each value g at pos, count b over the 3600 assignments of the other two
            pass
    for pos in range(3):
        for g in range(G):
            o = np.arange(G)
            if pos == 0: bvals = M[M[g, o[:, None]], o[None, :]]
            elif pos == 1: bvals = M[M[o[:, None], g], o[None, :]]
            else: bvals = M[M[o[:, None], o[None, :]], g]
            c = np.bincount(bvals.ravel(), minlength=G)
            ok1 &= bool((c == G).all())
    for bb in range(G):
        for pos in range(3):
            tab = T[pos][bb]   # determined value from the other two: every pair of the other two occurs exactly once
            ok2 &= tab.shape == (G, G)
    # pairwise uniform: for fixed b, the 3600 solutions project bijectively onto any two coordinates
    sols = [(a, c, int(T[2][0][a, c])) for a in range(G) for c in range(G)]
    for (p, q) in ((0, 1), (0, 2), (1, 2)):
        ok2 &= len(set((s[p], s[q]) for s in sols)) == G * G
    say('(a) b_j uniform given x_v (every position, every value):', ok1, '| pairwise uniform R_b:', ok2)

def part_b():
    for d in (4, 5):
        for n in (48, 96, 192, 384, 768):
            if (n * d) % 3: continue
            vals = []
            for rep in range(5):
                W = regular(n, d, rng); occ = [[] for _ in range(n)]
                for j, w in enumerate(W):
                    for v in w: occ[v].append(j)
                tree1 = 0
                for v in range(n):
                    others = [u for j in occ[v] for u in W[j] if u != v]
                    tree1 += len(others) == len(set(others))
                pairs = {}
                for j, w in enumerate(W):
                    for a in range(3):
                        for c in range(a + 1, 3):
                            pairs.setdefault(frozenset((w[a], w[c])), []).append(j)
                coll = sum(len(l) * (len(l) - 1) // 2 for l in pairs.values())
                vals.append((tree1 / n, coll))
            say('(b) d=%d n=%d: radius-1 tree balls %.3f, pairs of constraints sharing 2 variables (mean of 5) %.1f'
                % (d, n, np.mean([v[0] for v in vals]), np.mean([v[1] for v in vals])))

def bp(n, W, b, iters, init_msgs=None, fixed=None, damp=0.5):
    m = len(W)
    occ = [[] for _ in range(n)]
    for j, w in enumerate(W):
        for r, v in enumerate(w): occ[v].append((j, r))
    # var->factor messages mu[j][r], factor->var msgs nu[j][r]
    mu = init_msgs if init_msgs is not None else nrng.dirichlet(np.ones(G), size=(m, 3))
    nu = np.full((m, 3, G), 1.0 / G)
    for it in range(iters):
        new = np.empty_like(nu)
        for j, w in enumerate(W):
            bb = b[j]
            # to pos 2 from (0,1); to pos 0 from (1,2); to pos 1 from (0,2)
            new[j, 2] = np.bincount(T[2][bb].ravel(), weights=np.outer(mu[j, 0], mu[j, 1]).ravel(), minlength=G)
            new[j, 0] = np.bincount(T[0][bb].ravel(), weights=np.outer(mu[j, 1], mu[j, 2]).ravel(), minlength=G)
            new[j, 1] = np.bincount(T[1][bb].ravel(), weights=np.outer(mu[j, 0], mu[j, 2]).ravel(), minlength=G)
        new /= new.sum(axis=2, keepdims=True)
        nu = damp * nu + (1 - damp) * new
        marg = np.ones((n, G))
        for v in range(n):
            for (j, r) in occ[v]: marg[v] *= nu[j, r]
            if fixed is not None and fixed[v] >= 0: marg[v] = 0; marg[v][fixed[v]] = 1
            marg[v] /= marg[v].sum() if marg[v].sum() > 0 else 1
        for v in range(n):
            for (j, r) in occ[v]:
                x = marg[v] / np.maximum(nu[j, r], 1e-300)
                if fixed is not None and fixed[v] >= 0: x = np.zeros(G); x[fixed[v]] = 1
                s = x.sum(); mu[j, r] = x / s if s > 0 else np.full(G, 1.0 / G)
    return marg, mu

def propagate(n, W, b, x, occ):
    stack = [v for v in range(n) if x[v] >= 0]
    while stack:
        v = stack.pop()
        for j in occ[v]:
            w = W[j]; known = [x[t] >= 0 for t in w]
            if all(known):
                if prod3(*(x[t] for t in w)) != b[j]: return False
            elif sum(known) == 2:
                pos = known.index(False); o = [w[q] for q in range(3) if q != pos]
                x[w[pos]] = solve3(pos, (x[o[0]], x[o[1]]), b[j]); stack.append(w[pos])
    return True

def decimate(n, W, b, iters=15):
    occ = [[] for _ in range(n)]
    for j, w in enumerate(W):
        for v in w: occ[v].append(j)
    x = [-1] * n; mu = None; steps = 0
    while min(x) < 0:
        marg, mu = bp(n, W, b, iters, init_msgs=mu, fixed=x)
        free = [v for v in range(n) if x[v] < 0]
        v = max(free, key=lambda u: marg[u].max())
        x[v] = int(marg[v].argmax()); steps += 1
        if not propagate(n, W, b, x, occ): return False, steps
    return all(prod3(*(x[t] for t in w)) == b[j] for j, w in enumerate(W)), steps

def part_c():
    for d in (4, 5):
        for n in (24, 48, 96):
            if (n * d) % 3: continue
            ovs, pol, succ = [], [], 0
            for rep in range(4):
                W = regular(n, d, rng); x = [rng.randrange(G) for _ in range(n)]; b = phi(W, x)
                marg, _ = bp(n, W, b, 60)
                ovs.append(float(np.mean([marg[v].argmax() == x[v] for v in range(n)])))
                pol.append(float(np.mean([marg[v].max() for v in range(n)])))
                ok, st = decimate(n, W, b); succ += ok
            say('(c) d=%d n=%d BP overlap with planted %.3f (chance 0.017), mean max-marginal %.4f (uniform 0.0167); decimation success %d/4'
                % (d, n, np.mean(ovs), np.mean(pol), succ))

def part_d():
    for d in (4, 5):
        for n in (9, 12, 18, 24, 36):
            if (n * d) % 3: continue
            succ = 0; NT = 5
            for rep in range(NT):
                W = regular(n, d, rng); x = [rng.randrange(G) for _ in range(n)]; b = phi(W, x)
                ok, st = minconf(W, b, n, 20000 * n); succ += ok
            say('(d) d=%d n=%d min-conflicts (20000n steps) solved %d/%d planted' % (d, n, succ, NT))

def minconf(W, b, n, steps):
    occ = [[] for _ in range(n)]
    for j, w in enumerate(W):
        for v in w: occ[v].append(j)
    x = [rng.randrange(G) for _ in range(n)]
    def bad(j): u, v, w = W[j]; return prod3(x[u], x[v], x[w]) != b[j]
    B = set(j for j in range(len(W)) if bad(j))
    for st in range(steps):
        if not B: return True, st
        j = rng.choice(tuple(B)); v = rng.choice(W[j])
        if rng.random() < 0.1: x[v] = rng.randrange(G)
        else:
            best = None
            for g in range(G):
                old = x[v]; x[v] = g; c = sum(1 for jj in occ[v] if bad(jj)); x[v] = old
                if best is None or c < best[0] or (c == best[0] and rng.random() < 0.3): best = (c, g)
            x[v] = best[1]
        for jj in occ[v]:
            if bad(jj): B.add(jj)
            else: B.discard(jj)
    return False, steps

if __name__ == '__main__':
    parts = sys.argv[1] if len(sys.argv) > 1 else 'abcd'
    t0 = time.time()
    if 'a' in parts: part_a()
    if 'b' in parts: part_b()
    if 'c' in parts: part_c()
    if 'd' in parts: part_d()
    say('done %.0fs' % (time.time() - t0))
