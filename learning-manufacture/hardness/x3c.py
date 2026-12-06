"""Single cell, t=1 (theta=0.5): is the all-ones state a reachable final  <=>  the 3-set family has an exact cover?"""
import os
import sys, itertools, random
sys.path.insert(0, os.path.join(os.environ.get("KERNEL_R", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "kernel-R")), "research/order-necessity"))
from closure import reachable_finals
def exact_cover(n, fam):
    def rec(unc, avail):
        if not unc: return True
        p = min(unc)
        return any(rec(unc - s, [t for t in avail if not (t & s)]) for s in avail if p in s)
    return rec(frozenset(range(n)), fam)
rng = random.Random(int(sys.argv[1])); ok = bad = yes = 0
for trial in range(int(sys.argv[2])):
    n = rng.choice([6, 9]); m = rng.randint(3, 10)
    fam = list({frozenset(rng.sample(range(n), 3)) for _ in range(m)})
    cells = [([("x", i) for i in range(n)], 0.5)]
    F, _ = reachable_finals(cells, fam, C=1)
    a = tuple([1] * n) in F; b = exact_cover(n, fam)
    yes += b; ok += (a == b); bad += (a != b)
print("agree", ok, "mismatch", bad, "with exact cover", yes)
