"""Instance writer for srpc/indpoly. Families:
  forge n c walk seed      natural-key far forgery (ec.py model: greedy key W, t valid swaps), clean only
  honest n seed k          honest key W (satisfiable): the k-th draw (k = 0, 1, ...) of ec.gen(n, 3) from Random(seed)
  count3 m deg seed        sparse Count3: random 3-subsets of m points (m % 3 != 0), every point required
  php n                    functional PHP: n+1 pigeons (required), n holes (at most once)
  gold n mo seed           one-hot history encoding of a Goldreich xorAnd formula, y outside the image
  cube <file>              (helper) same formula as <file> with conflicts as degree-2 axioms in the plain cube
Output file format: nv nconf nax / pairs / axioms (nterms {coef k vars}).
Every family is deterministic in its arguments (seeded random.Random), so instances are regenerated, not stored."""
import sys, random, itertools

def write_ec(path, E, required, info=''):
    E = [frozenset(e) for e in E]
    conf = [(i, j) for i in range(len(E)) for j in range(i + 1, len(E)) if E[i] & E[j]]
    ax = []
    for v in required:
        ax.append([(-1, [])] + [(1, [j]) for j, e in enumerate(E) if v in e])
    with open(path, 'w') as f:
        f.write('%d %d %d\n' % (len(E), len(conf), len(ax)))
        for a, b in conf: f.write('%d %d\n' % (a, b))
        for t in ax: f.write('%d ' % len(t) + ' '.join('%d %d %s' % (c, len(vs), ' '.join(map(str, vs))) for c, vs in t) + '\n')
    with open(path + '.info', 'w') as f: f.write(info + '\n')

def forge(n, c, t, rng):
    from ec import gen, edges_in, public_valid, classify
    while True:
        H, P, W = gen(n, c, rng); Wp = set(W); steps = 0; tries = 0
        while steps < t and tries < 5000:
            tries += 1; a = rng.choice(sorted(Wp)); b = rng.choice([x for x in range(n) if x not in Wp])
            W2 = (Wp - {a}) | {b}
            if public_valid(H, W2): Wp = W2; steps += 1
        if steps < t: continue
        E = edges_in(H, Wp)
        if classify(E, Wp) == 'clean': return E, sorted(Wp)

def count3(m, deg, rng):
    while True:
        E = set()
        while len(E) < deg * m // 3: E.add(tuple(sorted(rng.sample(range(m), 3))))
        E = sorted(E)
        if set(v for e in E for v in e) == set(range(m)): return E, list(range(m))

def php(n):
    E = [(('p', i), ('h', j)) for i in range(n + 1) for j in range(n)]
    return E, [('p', i) for i in range(n + 1)]

def xorand(y): return y[0] ^ y[1] ^ y[2] ^ (y[3] & y[4])

def gold(n, mo, rng):
    """One-hot history encoding (exact cover). Points: cell i (required), output j (required), and (i,j,b) for i in S_j.
    Writer x_{i,b} covers cell i and (i,j,1-b) for all j with i in S_j. Minterm z_{j,a}, a in P^{-1}(y_j), covers
    output j and (i,j,a_i). Points (i,j,b) are required too: in a consistent history both (i,j,0),(i,j,1) are
    covered exactly once (one by the writer, one by the minterm); a disagreement double-covers one of them.
    y is drawn uniformly and rejected until it is outside the image of x -> P(x_S)."""
    while True:
        S = [tuple(rng.sample(range(n), 5)) for _ in range(mo)]
        img = set()
        for x in range(1 << n):
            img.add(tuple(xorand(tuple((x >> s) & 1 for s in Sj)) for Sj in S))
        if len(img) == 1 << mo: continue
        import os
        while True:
            y = tuple(rng.randint(0, 1) for _ in range(mo))
            if os.environ.get('GOLD_SAT'):   # soundness control: y inside the image
                if y in img: break
            elif y not in img: break
        E = []
        for i in range(n):
            for b in (0, 1):
                E.append(tuple([('c', i)] + [('q', i, j, 1 - b) for j in range(mo) if i in S[j]]))
        for j in range(mo):
            for a in itertools.product((0, 1), repeat=5):
                if xorand(a) != y[j]: continue
                E.append(tuple([('o', j)] + [('q', S[j][k], j, a[k]) for k in range(5)]))
        pts = sorted(set(v for e in E for v in e), key=str)
        return E, pts, S, y

def cube(src, dst):
    L = open(src).read().split('\n'); nv, nc, na = map(int, L[0].split())
    pairs = L[1:1 + nc]; axl = L[1 + nc:1 + nc + na]
    with open(dst, 'w') as f:
        f.write('%d 0 %d\n' % (nv, na + nc))
        for l in axl: f.write(l + '\n')
        for p in pairs: a, b = p.split(); f.write('1 1 2 %s %s\n' % (a, b))

if __name__ == '__main__':
    kind = sys.argv[1]; out = sys.argv[-1]
    if kind == 'forge':
        n, c, t, seed = int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
        E, W = forge(n, c, t, random.Random(seed)); write_ec(out, E, W, 'forge n=%d c=%g t=%d seed=%d m=%d E=%d' % (n, c, t, seed, len(W), len(E)))
    elif kind == 'honest':
        from ec import gen, edges_in
        n, seed, k = map(int, sys.argv[2:5]); rng = random.Random(seed)
        for _ in range(k + 1): H, P, W = gen(n, 3, rng)
        E = edges_in(H, W); write_ec(out, E, sorted(W), 'honest SAT m=%d E=%d' % (len(W), len(E)))
    elif kind == 'count3':
        m, deg, seed = map(int, sys.argv[2:5]); E, W = count3(m, deg, random.Random(seed)); write_ec(out, E, W, 'count3 m=%d E=%d' % (m, len(E)))
    elif kind == 'php':
        n = int(sys.argv[2]); E, W = php(n); write_ec(out, E, W, 'php n=%d' % n)
    elif kind == 'gold':
        n, mo, seed = map(int, sys.argv[2:5]); E, W, S, y = gold(n, mo, random.Random(seed))
        write_ec(out, E, W, 'gold n=%d mo=%d vars=%d points=%d' % (n, mo, len(E), len(W)))
    elif kind == 'cnf':   # random 3-CNF in the plain Boolean cube (no conflicts): falsity polynomial prod(1-l)
        n, mcl, seed = map(int, sys.argv[2:5]); rng = random.Random(seed); ax = []
        for _ in range(mcl):
            vs = rng.sample(range(n), 3); sg = [rng.randint(0, 1) for _ in vs]
            poly = {(): 1}
            for v, sgn in zip(vs, sg):   # literal v (sgn=1) false <-> factor (1-x_v); literal not-v false <-> factor x_v
                new = {}
                for mo, c in poly.items():
                    if sgn: new[mo] = new.get(mo, 0) + c; m2 = tuple(sorted(mo + (v,))); new[m2] = new.get(m2, 0) - c
                    else: m2 = tuple(sorted(mo + (v,))); new[m2] = new.get(m2, 0) + c
                poly = new
            ax.append([(c, list(mo)) for mo, c in poly.items() if c])
        with open(out, 'w') as f:
            f.write('%d 0 %d\n' % (n, len(ax)))
            for t in ax: f.write('%d ' % len(t) + ' '.join('%d %d %s' % (c, len(vs), ' '.join(map(str, vs))) for c, vs in t) + '\n')
        open(out + '.info', 'w').write('cnf3 n=%d m=%d seed=%d\n' % (n, mcl, seed))
    elif kind == 'cube':
        cube(sys.argv[2], out)

def edges_file(E, path):
    pts = sorted(set(v for e in E for v in e), key=str); idx = {v: i for i, v in enumerate(pts)}
    with open(path, 'w') as f:
        f.write('%d %d\n' % (len(pts), len(E)))
        for e in E: f.write('%d ' % len(e) + ' '.join(str(idx[v]) for v in e) + '\n')
