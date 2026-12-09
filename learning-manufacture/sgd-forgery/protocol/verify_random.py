"""Independent pure-Python exact verifier for single-epoch random-order certificates (no shared code with mc.c).
Model B dumps: regenerates the instance from (n,k,seed) itself. Model A dumps: uses the committed dataset
stored in the dump line. Claim checked: pi is a permutation of all rows, e updates in replay(pi), and
replay(pi) == replay(pi without e).
Usage: python3 -I verify_random.py certificates/bdump_300_45_2.txt adump_*.txt"""
import sys, json, random, re
def data(n, k, s, sd):
    rg = random.Random(sd); wt = [rg.gauss(0, 1) for _ in range(k)]
    seen = set(); X = []; Y = []
    while len(X) < n:
        T = tuple(sorted(rg.sample(range(k), s))); y = 1 if sum(wt[j] for j in T) >= 0 else -1
        if (T, y) in seen: continue
        seen.add((T, y)); X.append(T); Y.append(y)
    return X, Y
def replay(seq, X, Y, k):
    w = [0] * k; upd = {}
    for i in seq:
        m = Y[i] * sum(w[f] for f in X[i])
        upd[i] = m < 1
        if m < 1:
            for f in X[i]: w[f] += Y[i]
    return w, upd
def check(line, X, Y, k):
    v = list(map(int, line.split())); e, pi = v[0], v[1:]
    if sorted(pi) != list(range(len(X))): return False
    w1, u1 = replay(pi, X, Y, k); w2, _ = replay([i for i in pi if i != e], X, Y, k)
    return u1[e] and w1 == w2
tot = ok = 0
for fn in sys.argv[1:]:
    m = re.search(r'bdump_(\d+)_(\d+)_(\d+)', fn)
    if m:
        n, k, sd = map(int, m.groups()); X, Y = data(n, k, 5, sd)
        for line in open(fn):
            if line.strip(): tot += 1; ok += check(line, X, Y, k)
    else:
        for line in open(fn):
            d = json.loads(line); X = [tuple(x) for x in d['X']]
            tot += 1; ok += check(d['line'], X, d['Y'], d['k'])
print(json.dumps(dict(files=len(sys.argv) - 1, claimed=tot, verified=ok)))
