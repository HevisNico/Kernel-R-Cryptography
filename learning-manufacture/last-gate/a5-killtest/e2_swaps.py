"""E2: pseudo-lived states and swap neighbours of planted s_b."""
import sys, random, itertools, json, time
sys.path.insert(0, '.')
from ktarget import *
from pysat.solvers import Cadical153
P = PA
out = open('logs/e2_swaps.jsonl', 'w')
random.seed(11)

def local_cov(G, s):
    H = set(G.H)
    covered = set()
    for L in G.les:
        if L <= s: covered |= L
    return all(p in covered for p in s if p not in H)

def lived(G, s):
    cls, var, cand = cover_cnf(G, s)
    if any(len(c) == 0 for c in cls): return False
    with Cadical153(bootstrap_with=cls) as S:
        return S.solve()

t0 = time.time()
for n, D in [(12, 2), (16, 2), (20, 2), (16, 3), (24, 2)]:
    m = int(D * n)
    for trial in range(6):
        W = random_wiring(n, m)
        G = Gadget(P, W, n)
        x = [random.randint(0, 1) for _ in range(n)]
        b = evalf(P, W, x)
        s = G.state_b(b)
        # (a) random b: locally covered? lived?
        rb = [random.randint(0, 1) for _ in range(m)]
        srb = G.state_b(rb)
        rec = dict(kind='random_b', n=n, D=D, trial=trial, local_cov=local_cov(G, srb), lived=lived(G, srb))
        out.write(json.dumps(rec) + '\n')
        rec = dict(kind='planted_b', n=n, D=D, trial=trial, local_cov=local_cov(G, s), lived=lived(G, s))
        out.write(json.dumps(rec) + '\n')
        outside = [G.idx[('C', j, 1 - b[j])] for j in range(m)]
        H = set(G.H)
        inner = [p for p in s if p not in H]
        # stratified sample of swaps by type of removed port
        bytype = {}
        for p in inner:
            nm = G.names[p]
            bytype.setdefault(nm[0], []).append(p)
        for typ, plist in bytype.items():
            for _ in range(40):
                p = random.choice(plist); q = random.choice(outside)
                if typ == 'C' and random.random() < 0.5:   # half of C swaps: same constraint (= flip of b_j)
                    j = G.names[p][1]; q = G.idx[('C', j, 1 - b[j])]
                s2 = (s - {p}) | {q}
                same = (typ == 'C' and G.names[q][1] == G.names[p][1])
                rec = dict(kind='swap', n=n, D=D, trial=trial, removed=typ, same_constraint=same,
                           local_cov=local_cov(G, s2), lived=lived(G, s2))
                out.write(json.dumps(rec) + '\n')
        out.flush()
    print(n, D, round(time.time() - t0), flush=True)
    if time.time() - t0 > 1400: break
