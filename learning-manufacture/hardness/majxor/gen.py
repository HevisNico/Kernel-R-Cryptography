"""Instances for MAJ5∘XOR_r: n vars, m=round(Delta*n) outputs, each a uniform injective 5r-tuple
(random.sample); block t = positions t*r..t*r+r-1; y uniform.  Variables 1..n (DIMACS)."""
import random, itertools
def P(z, r):
    return 1 if sum(sum(z[t*r:(t+1)*r]) & 1 for t in range(5)) >= 3 else 0
def gen(n, delta, seed, r):
    rng = random.Random(seed * 1000003 + n * 7919 + int(delta * 1000) + 101 * r)
    m = int(round(delta * n))
    S = [rng.sample(range(n), 5 * r) for _ in range(m)]
    y = [rng.randrange(2) for _ in range(m)]
    return S, y
MAJ_FORBID = {yj: [b for b in itertools.product((0, 1), repeat=5) if (sum(b) >= 3) != yj] for yj in (0, 1)}
def blockvar(n, j, t): return n + 1 + 5 * j + t
def maj_clauses(n, S, y):
    cls = []
    for j, yj in enumerate(y):
        for b in MAJ_FORBID[yj]:
            cls.append([-blockvar(n, j, t) if b[t] else blockvar(n, j, t) for t in range(5)])
    return cls
def aux_cnf(n, S, y, r):
    """Tseitin-style: b_{j,t} <-> XOR of block (2^r clauses of width r+1) + 16 MAJ5 clauses on b."""
    cls = maj_clauses(n, S, y)
    for j, Sj in enumerate(S):
        for t in range(5):
            vs = [v + 1 for v in Sj[t * r:(t + 1) * r]] + [blockvar(n, j, t)]
            for a in itertools.product((0, 1), repeat=r + 1):
                if sum(a) & 1:  # forbid odd total parity (b = xor of block)
                    cls.append([-v if a[k] else v for k, v in enumerate(vs)])
    return cls
def xor_enc(n, S, y, r):
    xors = [([v + 1 for v in Sj[t * r:(t + 1) * r]] + [blockvar(n, j, t)], False)
            for j, Sj in enumerate(S) for t in range(5)]
    return maj_clauses(n, S, y), xors
def canon_cnf(S, y, r):
    cls = []
    for Sj, yj in zip(S, y):
        for z in itertools.product((0, 1), repeat=5 * r):
            if P(z, r) != yj:
                cls.append([(v + 1) if z[k] == 0 else -(v + 1) for k, v in enumerate(Sj)])
    return cls
