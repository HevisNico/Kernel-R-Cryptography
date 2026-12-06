"""For each fully-indistinguishable pair (ana_all), apply the same random sequence of further lessons (any input subset,
writing allowed) to both; check whether they ever become distinguishable (ana_all), and whether a single-port lesion reveals them."""
import os
import sys, itertools, random
sys.path.insert(0, os.path.join(os.environ.get("KERNEL_R", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "kernel-R")), "research/order-necessity"))
from closure import make_net, reachable_finals, step
import importlib.util
spec = importlib.util.spec_from_file_location("ix", "inexp.py")
src = open("inexp.py").read().split("MODES = ")[0]
exec(src)
seed = int(sys.argv[1]); N = int(sys.argv[2]); rng = random.Random(seed); r2 = random.Random(99)
pairs = 0; separated = 0; still_diff = 0; lesion_reveals = 0
for trial in range(N):
    n_ext = rng.choice([2, 3]); n_cells = rng.choice([2, 3, 4])
    cells = make_net(rng, n_ext, n_cells)
    alls = [frozenset(s) for r in range(1, n_ext + 1) for s in itertools.combinations(range(n_ext), r)]
    lessons = rng.sample(alls, rng.randint(1, len(alls)))
    F, _ = reachable_finals(cells, lessons, 4)
    if F is None or len(F) < 2: continue
    F = sorted(F)
    for a, b in itertools.combinations(F, 2):
        if signature(cells, a, alls, "ana_all") != signature(cells, b, alls, "ana_all"): continue
        pairs += 1
        # lesion: zero one port, compare analog signatures
        rev = False
        for p in range(len(a)):
            la = list(a); lb = list(b); la[p] = 0; lb[p] = 0
            if signature(cells, tuple(la), alls, "ana_all") != signature(cells, tuple(lb), alls, "ana_all"): rev = True; break
        lesion_reveals += rev
        sep = False
        for rep in range(50):
            x, y = a, b
            for t in range(40):
                L = r2.choice(alls)
                x = step(cells, x, L)[0]; y = step(cells, y, L)[0]
                if signature(cells, x, alls, "ana_all") != signature(cells, y, alls, "ana_all"): sep = True; break
            if sep: break
        separated += sep; still_diff += (x != y)
print("seed", seed, "pairs", pairs, "separated by later learning", separated, "lesion of one port reveals", lesion_reveals)
