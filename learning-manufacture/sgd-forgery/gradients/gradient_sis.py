"""Do the update vectors of real training behave like uniform SIS columns?

The reduction in lean/ForgerySIS.lean turns a forger into a short nonzero vector of the lattice
    L(A) = {z in Z^N : A z = 0 (mod q)},
where the columns of A are the fixed-point update vectors of the N examples (q = 2^B). SIS is hard on
average when A is uniform modulo q. This script tests that hypothesis on real data in two ways.

1. Uniformity (subcommand 'uniformity'): distribution of the quantised update entries modulo 2^b
   (low bits) and modulo q (all bits), against the uniform distribution and its sampling noise.
   Subcommand 'silent': examples whose whole quantised update is zero, and repeated update vectors.
2. Lattice hardness (subcommand 'lattice'): LLL / BKZ-10 / BKZ-20 (latred) on L(A) for A built from
   real updates, against two null models with the same shape:
     uniform   - entries uniform modulo q (the hypothesis under which SIS is hard);
     shuffled  - each row (parameter) of the real A permuted across examples: same per-parameter
                 distribution of values, no dependence between parameters.
   The shortest nonzero vector found is reported (l2 and l_inf); every vector is verified exactly.

Sources (all bundled with scikit-learn, no download):
  lin-bc, lin-digits   linear model; update u_i = y_i x_i (perceptron / hinge update, eta absorbed
                       in the fixed-point scale); x standardised; bias included. This is the case the
                       Lean reduction covers (fixed update vector per example).
  mlp-bc, mlp-digits   one-hidden-layer ReLU network (16 units), logistic loss, float SGD for 5 epochs;
                       per-example gradients at that checkpoint. Outside the reduction (the update
                       of an example changes with the weights); included to see if the picture holds.
Fixed point: u = round(s * g) with one global scale s per source, chosen so that the 99th percentile
of |s*g| is 2^r (r = bits of dynamic range used); weights are B = 16 bit two's complement, q = 2^16.
"""
import argparse, json, math, os, subprocess, sys, time
import numpy as np
from sklearn.datasets import load_breast_cancer, load_digits

Q_BITS = 16
Q = 1 << Q_BITS

def standardise(X):
    X = X.astype(np.float64)
    sd = X.std(axis=0); keep = sd > 0
    X = (X[:, keep] - X[:, keep].mean(axis=0)) / sd[keep]
    return np.hstack([X, np.ones((len(X), 1))])

def dataset(name):
    if name == "bc":
        d = load_breast_cancer(); X = standardise(d.data); y = np.where(d.target == 1, 1.0, -1.0)
    else:
        d = load_digits(); X = standardise(d.data); y = np.where(d.target >= 5, 1.0, -1.0)
    return X, y

def mlp_gradients(X, y, hidden=16, epochs=5, lr=0.05, seed=0):
    rng = np.random.default_rng(seed); n, d = X.shape
    W1 = rng.normal(0, 1 / math.sqrt(d), (hidden, d)); b1 = np.zeros(hidden)
    w2 = rng.normal(0, 1 / math.sqrt(hidden), hidden); b2 = 0.0
    def grad(x, t):
        h = W1 @ x + b1; a = np.maximum(h, 0); o = w2 @ a + b2
        g_o = -t / (1 + math.exp(t * o))            # d/do of log(1 + exp(-t o))
        g_a = g_o * w2 * (h > 0)
        return np.outer(g_a, x), g_a, g_o * a, g_o
    for _ in range(epochs):
        for i in rng.permutation(n):
            gW1, gb1, gw2, gb2 = grad(X[i], y[i])
            W1 -= lr * gW1; b1 -= lr * gb1; w2 -= lr * gw2; b2 -= lr * gb2
    G = [np.concatenate([gW1.ravel(), gb1, gw2, [gb2]]) for gW1, gb1, gw2, gb2 in (grad(X[i], y[i]) for i in range(n))]
    return np.array(G).T                             # parameters x examples

def source(name):
    kind, data = name.split("-"); X, y = dataset("bc" if data == "bc" else "digits")
    if kind == "lin":
        return (X * y[:, None]).T                    # parameters x examples; update y_i x_i
    return mlp_gradients(X, y)

def quantise(G, r):
    s = (1 << r) / np.quantile(np.abs(G[G != 0]), 0.99)
    return np.rint(G * s).astype(np.int64)

# ---------------------------------------------------------------- 1. uniformity
def tv_uniform(vals, m):
    c = np.bincount(np.mod(vals, m), minlength=m) / len(vals)
    return 0.5 * np.abs(c - 1.0 / m).sum()

def uniformity(sources, rs, seed):
    rng = np.random.default_rng(seed)
    print("| source | r | entries | zero | TV mod 2 | TV mod 2^4 | TV mod 2^8 | TV mod 2^4, abs >= 2^6 | TV mod q | noise (mod 2^4, all / abs >= 2^6) |")
    print("|---|---|---|---|---|---|---|---|---|---|")
    for name in sources:
        G = source(name)
        for r in rs:
            U = quantise(G, r).ravel(); big = U[np.abs(U) >= 64]
            noise = lambda m, size: np.mean([tv_uniform(rng.integers(0, m, size), m) for _ in range(20)])
            nb = f"{noise(16, len(U)):.4f} / {noise(16, max(len(big), 1)):.4f}"
            tvq = tv_uniform(U, Q)
            print(f"| {name} | {r} | {len(U)} | {np.mean(U == 0):.3f} | {tv_uniform(U, 2):.4f} | {tv_uniform(U, 16):.4f} | "
                  f"{tv_uniform(U, 256):.4f} | {tv_uniform(big, 16) if len(big) else float('nan'):.4f} ({len(big)}) | {tvq:.4f} | {nb} |")
            sys.stdout.flush()

def silent(sources, rs):
    """Examples whose whole quantised update vector is zero, and examples sharing a full update vector."""
    print("| source | r | examples | whole update rounds to zero | in a group of identical full updates |")
    print("|---|---|---|---|---|")
    for name in sources:
        G = source(name)
        for r in rs:
            U = quantise(G, r).T; z = ~U.any(axis=1)
            _, c = np.unique(U, axis=0, return_counts=True)
            print(f"| {name} | {r} | {len(U)} | {z.sum()} ({z.mean():.1%}) | {int(c[c > 1].sum())} |")

# ---------------------------------------------------------------- 2. lattice
def reduce(rows, beta, latred, tlim):
    n = len(rows); m = len(rows[0])
    inp = f"{n} {m}\n" + "\n".join(" ".join(map(str, r)) for r in rows) + "\n"
    try:
        p = subprocess.run([latred, str(beta)], input=inp, capture_output=True, text=True, timeout=tlim)
    except subprocess.TimeoutExpired:
        return None
    if p.returncode: return None
    L = p.stdout.split("\n"); n2, _ = map(int, L[0].split())
    return [list(map(int, L[1 + i].split())) for i in range(n2)]

def centred(A):
    A = np.mod(A, Q); return np.where(A >= Q // 2, A - Q, A)

def shortest(A, beta, latred, tlim, W=128):
    """Embedding: rows (e_i | W a_i) and (0 | W q e_j); rows with zero tail are vectors of L(A)."""
    k, N = A.shape; A = centred(A)
    B = [[int(i == j) for j in range(N)] + [int(W * A[t, i]) for t in range(k)] for i in range(N)]
    B += [[0] * N + [W * Q * int(t == j) for t in range(k)] for j in range(k)]
    t0 = time.time(); R = reduce(B, beta, latred, tlim); dt = time.time() - t0
    if R is None: return None
    best = None
    for v in R:
        z = np.array(v[:N], dtype=object)
        if any(v[N:]) or not any(v[:N]): continue
        assert all(int(x) % Q == 0 for x in A.astype(object) @ z), "vector not in L(A)"
        l2 = math.sqrt(sum(int(x) ** 2 for x in z)); li = max(abs(int(x)) for x in z)
        if best is None or l2 < best[0]: best = (l2, li)
    return dict(l2=best[0], linf=best[1], t=round(dt, 2)) if best else dict(l2=None, linf=None, t=round(dt, 2))

def gaussian_heuristic(N, k):
    return math.sqrt(N / (2 * math.pi * math.e)) * Q ** (k / N)

def lattice(name, r, N, k, draws, betas, latred, tlim, seed):
    rng = np.random.default_rng(seed); U = quantise(source(name), r); P, n = U.shape
    for d in range(draws):
        cols = rng.choice(n, N, replace=False); rows = rng.choice(P, k, replace=False)
        real = U[np.ix_(rows, cols)]
        mats = dict(real=real, shuffled=np.array([rng.permutation(row) for row in real]),
                    uniform=rng.integers(0, Q, (k, N)))
        dup = sum(1 for i in range(N) for j in range(i + 1, N)
                  if np.array_equal(real[:, i], real[:, j]) or np.array_equal(real[:, i], -real[:, j]))
        rec = dict(source=name, r=r, N=N, k=k, draw=d, gh=round(gaussian_heuristic(N, k), 2), dup_pairs=dup,
                   zero_rows=int(np.sum(~real.any(axis=1))), max_abs=int(np.abs(real).max()))
        for m, A in mats.items():
            for beta in betas:
                rec[f"{m}_b{beta}"] = shortest(A, beta, latred, tlim)
        print(json.dumps(rec)); sys.stdout.flush()

if __name__ == "__main__":
    ap = argparse.ArgumentParser(); sub = ap.add_subparsers(dest="cmd", required=True)
    u = sub.add_parser("uniformity"); u.add_argument("--sources", default="lin-bc,lin-digits,mlp-bc,mlp-digits")
    u.add_argument("--r", default="6,10"); u.add_argument("--seed", type=int, default=1)
    s = sub.add_parser("silent"); s.add_argument("--sources", default="lin-bc,lin-digits,mlp-bc,mlp-digits")
    s.add_argument("--r", default="6,10,14")
    l = sub.add_parser("lattice"); l.add_argument("--source", required=True); l.add_argument("--r", type=int, required=True)
    l.add_argument("--N", type=int, required=True); l.add_argument("--k", type=int, required=True)
    l.add_argument("--draws", type=int, default=4); l.add_argument("--betas", default="0,10,20")
    l.add_argument("--latred", required=True); l.add_argument("--tlim", type=float, default=300)
    l.add_argument("--seed", type=int, default=1)
    a = ap.parse_args()
    if a.cmd == "silent":
        silent(a.sources.split(","), [int(x) for x in a.r.split(",")])
    elif a.cmd == "uniformity":
        uniformity(a.sources.split(","), [int(x) for x in a.r.split(",")], a.seed)
    else:
        lattice(a.source, a.r, a.N, a.k, a.draws, [int(b) for b in a.betas.split(",")], a.latred, a.tlim, a.seed)
