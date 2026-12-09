"""CHF3 polynomial-route tests (brute force, small n).

G1 (Gallai)      CHF3 yes  =>  some maximum Berge-forest covers W.
G2 (strong)      CHF3 yes  =>  every maximum Berge-forest covers W.            (expected false)
G3 (per-vertex)  CHF3 yes  <=> every vertex is covered by some maximum forest.  (would give P:
                 each test is a matroid-parity computation after contracting one triple)
G4 (deficiency)  min #uncovered over all forests  ==  min #uncovered over maximum forests.
Instance families: random sparse/dense, X3C-shaped (3q points), 'planted forest + noise', and
'near-Steiner' (many pairwise-intersecting triples).
"""
import random, itertools, sys
from collections import Counter
from chf3 import forests

rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
N = int(sys.argv[2]) if len(sys.argv) > 2 else 4000


def cover(H, F):
    return set().union(*[set(H[j]) for j in F]) if F else set()


def analyse(H, n):
    W = set(range(n))
    Fs = forests(H)
    mx = max(len(F) for F in Fs)
    maxF = [F for F in Fs if len(F) == mx]
    covF = [F for F in Fs if cover(H, F) == W]
    yes = bool(covF)
    g1 = (not yes) or any(len(F) == mx for F in covF)
    g2 = (not yes) or all(cover(H, F) == W for F in maxF)
    pv = all(any(v in cover(H, F) for F in maxF) for v in W)
    g3 = (yes == pv)
    d_all = min(n - len(cover(H, F)) for F in Fs)
    d_max = min(n - len(cover(H, F)) for F in maxF)
    return yes, g1, g2, g3, d_all == d_max


def fam_random(n):
    m = rng.randint(n // 2, 2 * n)
    return list({tuple(sorted(rng.sample(range(n), 3))) for _ in range(m)})


def fam_planted(n):
    # a random covering hyperforest + random extra triples
    verts = list(range(n)); rng.shuffle(verts)
    H = set(); covered = [verts[0]]; rest = verts[1:]
    while len(rest) >= 2:
        if rng.random() < 0.3 and len(rest) >= 3:
            a, b, c = rest[:3]; rest = rest[3:]; covered += [a, b, c]
            H.add(tuple(sorted((a, b, c))))
        else:
            x = rng.choice(covered); a, b = rest[:2]; rest = rest[2:]; covered += [a, b]
            H.add(tuple(sorted((x, a, b))))
    for _ in range(rng.randint(1, n)):
        H.add(tuple(sorted(rng.sample(range(n), 3))))
    return list(H)


def fam_dense_local(n):
    # many triples inside small windows: lots of 2-intersections
    H = set()
    for _ in range(rng.randint(n, 3 * n)):
        s = rng.randrange(n); w = [(s + i) % n for i in range(4)]
        H.add(tuple(sorted(rng.sample(w, 3))))
    return list(H)


stats = Counter()
bad = []
for trial in range(N):
    n = rng.choice([5, 7, 7, 8, 9, 9, 10, 11])
    fam = rng.choice([fam_random, fam_planted, fam_dense_local])
    H = fam(n)
    if not H or cover(H, range(len(H))) != set(range(n)):
        continue
    if len(H) > 22:
        H = H[:22]
        if cover(H, range(len(H))) != set(range(n)):
            continue
    yes, g1, g2, g3, g4 = analyse(H, n)
    stats[('instances', fam.__name__, 'yes' if yes else 'no')] += 1
    for name, ok in (('G1 Gallai', g1), ('G2 strong', g2), ('G3 per-vertex', g3), ('G4 deficiency', g4)):
        stats[(name, ok)] += 1
        if not ok and name != 'G2 strong' and len(bad) < 6:
            bad.append((name, n, H))
for k in sorted(stats, key=str):
    print(k, stats[k])
for b in bad:
    print('FAIL', b)
