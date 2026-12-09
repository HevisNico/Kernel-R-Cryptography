"""CHF3 (= lived at k=3, t=2, C=1 after the linear blocking check): does a 3-uniform family H on W
contain a Berge-acyclic subfamily covering W?

E1  lived(k=3,t=2,C=1) <=> blocking check + CHF3, against all orders (re-check of the CHF3 characterisation).
E2  Gallai test: when a covering forest exists, does some MAXIMUM Berge-forest cover W?
    (if yes, CHF3 reduces to matroid parity; Lovasz)
E3  minimal NO instances: every vertex in some triple, no covering forest; vertex-minimal catalogue.
"""
import random, itertools, sys
from collections import Counter
from law import finals_perm

rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 3)


def berge_acyclic(P):
    parent = {}
    def f(x):
        while parent.setdefault(x, x) != x:
            parent[x] = parent[parent[x]]; x = parent[x]
        return x
    for j, L in enumerate(P):
        for v in L:
            a, b = f(('e', j)), f(('v', v))
            if a == b:
                return False
            parent[a] = b
    return True


def forests(H):
    """All Berge-acyclic subfamilies (as index tuples), by DFS with incremental union-find check."""
    out = []
    m = len(H)
    def rec(i, chosen):
        if i == m:
            out.append(tuple(chosen)); return
        rec(i + 1, chosen)
        if berge_acyclic([H[j] for j in chosen] + [H[i]]):
            rec(i + 1, chosen + [i])
    rec(0, [])
    return out


def chf3(H, W):
    W = set(W)
    for F in forests(H):
        if set().union(*[set(H[j]) for j in F]) == W if F else not W:
            return True
    return False


def gallai(H, W):
    W = set(W)
    Fs = forests(H)
    mx = max(len(F) for F in Fs)
    cov = [F for F in Fs if (set().union(*[set(H[j]) for j in F]) if F else set()) == W]
    return bool(cov), any(len(F) == mx for F in cov), mx, (max(len(F) for F in cov) if cov else None)


if __name__ == '__main__':
    stats = Counter()
    # E1
    for trial in range(150):
        n = rng.randint(4, 7); m = rng.randint(2, 6)
        H = [tuple(sorted(rng.sample(range(n), 3))) for _ in range(m)]
        law = (2, 1, 1, 'sum')
        F = finals_perm(law, n, H)
        for W in itertools.product((0, 1), repeat=n):
            Ws = {p for p in range(n) if W[p]}
            block = all(set(L) <= Ws or len(set(L) & Ws) >= 2 for L in H)
            inside = [L for L in H if set(L) <= Ws]
            pred = block and chf3(inside, Ws)
            stats[('E1 lived(3,2,1) <=> block + CHF3', pred == (tuple(W) in F))] += 1
    # E2 / E3
    gal_fail = []
    minimal_no = []
    for trial in range(int(sys.argv[2]) if len(sys.argv) > 2 else 3000):
        n = rng.choice([5, 7, 7, 9, 9, 9, 11]); m = rng.randint(n // 2, n + 2)
        H = list({tuple(sorted(rng.sample(range(n), 3))) for _ in range(m)})
        if set().union(*map(set, H)) != set(range(n)):
            continue
        cov, gal, mx, mxcov = gallai(H, range(n))
        stats[('E2 covering forest exists', cov)] += 1
        if cov:
            stats[('E2 some maximum forest covers (Gallai holds)', gal)] += 1
            if not gal and len(gal_fail) < 5:
                gal_fail.append((n, H, mx, mxcov))
        else:
            minimal_no.append((n, H))
    for k in sorted(stats, key=str):
        print(k, stats[k])
    for g in gal_fail[:3]:
        print('Gallai failure: n=%d max forest=%d, best covering forest=%d, H=%s' % (g[0], g[2], g[3], g[1]))
    # E3: vertex-count spectrum of NO instances (all vertices covered by some triple)
    print('E3 NO instances (every vertex in a triple, no covering forest):', Counter(n for n, H in minimal_no))
