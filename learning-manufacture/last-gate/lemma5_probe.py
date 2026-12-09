# Lemma 4/5 probe on random 4-regular curricula: at minimal uncoverable sets S, for a in S and a packing Q covering
# S-a, is a "good" (finite AND-OR augmentation derivation exists)?  good => failure is a conflict (Lemma-5 type);
# not good => local blocking; then report the expansion ratio |N(F)|/|F| of the thin witness F.
import os
import sys, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cover import Cover
from reg import regular
from kappa_cegar import kappa1
from prover_sim import shrink
def goodness(C, S, Q, a):
    S = set(S); Kx = {}
    for j in Q:
        for v in C[j]: Kx[v] = j
    inc = {}
    for j, t in enumerate(C):
        for v in t: inc.setdefault(v, []).append(j)
    G = set(); changed = True
    while changed:
        changed = False
        for x in S - G:
            for L in inc[x]:
                if L == Kx.get(x): continue
                Ls = set(C[L]); ok = True
                for K in set(Kx[v] for v in Ls - {x} if v in Kx):
                    if K == Kx.get(x): continue
                    if any(y not in G for y in (set(C[K]) & S) - Ls): ok = False; break
                if ok: G.add(x); changed = True; break
    if a in G: return True, None
    X = S - G; Y = set(Kx[x] for x in X if x in Kx); F = set(Y)
    for x in X: F |= set(L for L in inc[x] if L != Kx.get(x))
    N = set(v for j in F for v in C[j])
    return False, (len(X), len(F), len(N) / len(F))
n_list = [int(a) for a in sys.argv[1].split(',')]; trials = int(sys.argv[2]); rng = random.Random(int(sys.argv[3]))
for n in n_list:
    st = dict(inst=0, sets=0, pairs=0, good=0, blocked=0); ratios = []
    for _ in range(trials):
        C = regular(n, 4, rng); k, it, S0 = kappa1(n, C, rng, 30)
        if k is None or isinstance(S0, str): continue
        st['inst'] += 1; cv = Cover(n, C)
        sets = [S0] + [shrink(cv, list(range(n)), rng) for _ in range(3)]
        for S in sets:
            st['sets'] += 1
            for a in S:
                Q = cv.coverable([v for v in S if v != a]); Q = [j for j in Q if set(C[j]) & set(S)]
                st['pairs'] += 1; g, w = goodness(C, S, Q, a)
                if g: st['good'] += 1
                else: st['blocked'] += 1; ratios.append(w)
    print(n, st, 'blocked witnesses (|X|,|F|,N/F) sample:', sorted(ratios, key=lambda t: t[2])[:4],
          'max N/F among blocked:', max((t[2] for t in ratios), default=None), flush=True)
