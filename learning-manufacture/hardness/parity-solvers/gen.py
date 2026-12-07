"""Instance generator for tau formulas: P(z)=z0^z1^z2^(z3&z4), m=round(Delta*n) outputs,
uniform injective 5-tuples, uniform target y.  Variables 1..n (DIMACS)."""
import random, itertools

def P(z):
    return z[0] ^ z[1] ^ z[2] ^ (z[3] & z[4])

def gen(n, delta, seed):
    rng = random.Random(seed * 1000003 + n * 7919 + int(delta * 1000))
    m = int(round(delta * n))
    S = [rng.sample(range(n), 5) for _ in range(m)]
    y = [rng.randrange(2) for _ in range(m)]
    return S, y

def canon_cnf(S, y):
    """canonCNF: for each output, one 5-clause per falsifying assignment (16 per output)."""
    cls = []
    for Sj, yj in zip(S, y):
        for z in itertools.product((0, 1), repeat=5):
            if P(z) != yj:   # falsifying assignment -> clause excluding it
                cls.append([(v + 1) if z[k] == 0 else -(v + 1) for k, v in enumerate(Sj)])
    return cls

def xor_encoding(S, y, n):
    """Native XOR: x_S0 ^ x_S1 ^ x_S2 ^ a_j = y_j, a_j <-> x_S3 & x_S4 (3 clauses)."""
    cls, xors = [], []
    for j, (Sj, yj) in enumerate(zip(S, y)):
        a = n + 1 + j
        u, w = Sj[3] + 1, Sj[4] + 1
        cls += [[-a, u], [-a, w], [a, -u, -w]]
        xors.append(([Sj[0] + 1, Sj[1] + 1, Sj[2] + 1, a], bool(yj)))
    return cls, xors
