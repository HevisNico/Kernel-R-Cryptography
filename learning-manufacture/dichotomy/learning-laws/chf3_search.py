"""Adversarial hill-climbing for a counterexample to G1 (Gallai): a YES instance of CHF3 in which every
covering Berge-forest is smaller than the maximum Berge-forest.  Score of a YES instance:
  nu(H) - (largest covering forest)          (>= 1 is a counterexample)
tie-broken by  (#maximum forests that leave a vertex uncovered) / (#maximum forests)  (pressure).
Also records G4 (min deficiency over all forests == over maximum forests) on every visited instance.
"""
import random, itertools, sys
from collections import Counter
from chf3 import forests

seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
rng = random.Random(seed)
STEPS = int(sys.argv[2]) if len(sys.argv) > 2 else 3000


def cover(H, F):
    return set().union(*[set(H[j]) for j in F]) if F else set()


def score(H, n):
    W = set(range(n))
    if cover(H, range(len(H))) != W:
        return None
    Fs = forests(H)
    nu = max(len(F) for F in Fs)
    cov = [len(F) for F in Fs if cover(H, F) == W]
    maxF = [F for F in Fs if len(F) == nu]
    d_all = min(n - len(cover(H, F)) for F in Fs)
    d_max = min(n - len(cover(H, F)) for F in maxF)
    if not cov:
        return ('no', d_all == d_max)
    bad = sum(1 for F in maxF if cover(H, F) != W) / len(maxF)
    return (nu - max(cov) + bad, d_all == d_max)


stats = Counter()
best = (-1, None)
for restart in range(STEPS // 300 + 1):
    n = rng.choice([7, 9, 9, 11])
    allT = list(itertools.combinations(range(n), 3))
    H = rng.sample(allT, rng.randint(n // 2 + 1, n + 3))
    s = score(H, n)
    cur = s[0] if s and s[0] != 'no' else -1
    for step in range(300):
        H2 = list(H)
        r = rng.random()
        if r < 0.4 and len(H2) > 2:
            H2.pop(rng.randrange(len(H2)))
        elif r < 0.8 and len(H2) < 18:
            T = rng.choice(allT)
            if T not in H2:
                H2.append(T)
        else:
            if H2:
                H2[rng.randrange(len(H2))] = rng.choice(allT)
        s2 = score(H2, n)
        if s2 is None:
            continue
        stats[('G4 deficiency identity', s2[1])] += 1
        if s2[0] == 'no':
            continue
        stats['visited yes'] += 1
        if s2[0] >= 1:
            stats['G1 COUNTEREXAMPLE'] += 1
            print('G1 counterexample', n, sorted(H2)); sys.stdout.flush()
        if s2[0] >= cur or rng.random() < 0.05:
            H, cur = H2, s2[0]
            if cur > best[0]:
                best = (cur, (n, sorted(H)))
for k in sorted(stats, key=str):
    print(k, stats[k])
print('best pressure score (<1 means G1 survived):', best)
