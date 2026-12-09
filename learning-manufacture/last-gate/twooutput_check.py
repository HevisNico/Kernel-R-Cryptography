import os
import random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lastgate_check import analyze, pc
from gadget_check import build_gadget
random.seed(5)

def changes(n, F):
    N = 1 << n
    order = sorted(range(N), key=pc)
    lo = [0]*N
    for x in order:
        lo[x] = max([lo[x ^ (1<<i)] + (F[x ^ (1<<i)] != F[x]) for i in range(n) if x>>i & 1], default=0)
    hi = [0]*N
    for x in reversed(order):
        hi[x] = max([hi[x | (1<<i)] + (F[x | (1<<i)] != F[x]) for i in range(n) if not x>>i & 1], default=0)
    return lo, hi

def rand_mono(n):
    N = 1 << n
    while True:
        wts = [random.random() for _ in range(n)]; th = random.uniform(0.2, 0.9)*sum(wts)
        H = [int(sum(wts[i] for i in range(n) if x>>i & 1) >= th) for x in range(N)]
        # sprinkle: random up-set union
        for _ in range(random.randint(0, 3)):
            s = random.randrange(N)
            for x in range(N):
                if x & s == s: H[x] = 1
        if H[0] == 0 and H[N-1] == 1: return H

for m in (3, 4):
    n = (1 << m) - 1; M = 1 << (m-1); a = M - 2
    bad = 0
    for trial in range(40 if m == 4 else 300):
        H = rand_mono(n)
        F = [(pc(x) % 2) if pc(x) <= a else H[x] for x in range(1 << n)]
        lo, hi = changes(n, F)
        ok = all(lo[x] + hi[x] <= M - 1 for x in range(1 << n))
        ok &= max(lo[x] + hi[x] for x in range(1 << n)) == M - 1
        ok &= all(lo[x] == a + H[x] and hi[x] == 1 - H[x] for x in range(1 << n) if pc(x) > a)
        if not ok: bad += 1
    print('two-output pinning, m =', m, 'bad', bad)

# gadget N=1 padded to n=15: hard case and d(f) <= M-1 iff A,B disjoint
keys = [(y, w) for y in range(2) for w in range(2)]
bad = 0; tot = 0
for trial in range(12):
    VA = {k: random.random() < 0.4 for k in keys}; VB = {k: random.random() < 0.4 for k in keys}
    Z, n0, *_ = build_gadget(1, 1, VA, VB)
    n = 15; pad = n - n0; M = 8
    Zf = [bool(Z[x & ((1 << n0) - 1)]) for x in range(1 << n)]
    f = [((pc(x) + 1) % 2) ^ (0 if Zf[x] else 1) for x in range(1 << n)]
    w, d, u, order = analyze(n, f)
    A = {y for y in range(2) if VA[(y,0)] or VA[(y,1)]}; B = {y for y in range(2) if VB[(y,0)] or VB[(y,1)]}
    tot += 1
    ok = f[0] == 1 and f[-1] == 0 and ((max(d) <= M - 1) == (not (A & B)))
    if not ok: bad += 1
print('padded gadget hard case / d(f) check: bad', bad, 'of', tot)
