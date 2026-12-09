"""Independent re-verification of committed-order certificates (pure Python simulator, separate from plant.sim) of every committed forgery
in the given json files (commit.py, commit_steer.py, commit_direct.py; .json or .json.gz): pi is a permutation of all n examples, e updates in replay(pi), and replay(pi)
== replay(pi without e). No code is shared with plant.py.
Usage: python3 -I verify_committed.py certificates/*.json.gz"""
import sys, json, random, re, gzip
def data(n, k, s, sd):
    rg = random.Random(sd); wt = [rg.gauss(0, 1) for _ in range(k)]
    rows = set(); X = []; Y = []
    while len(X) < n:
        T = tuple(sorted(rg.sample(range(k), s))); y = 1 if sum(wt[j] for j in T) >= 0 else -1
        if (T, y) in rows: continue
        rows.add((T, y)); X.append(T); Y.append(y)
    return X, Y
def run(seq, X, Y, k):
    w = [0] * k; ups = {}
    for i in seq:
        m = Y[i] * sum(w[f] for f in X[i]); ups[i] = m < 1
        if m < 1:
            for f in X[i]: w[f] += Y[i]
    return w, ups
tot = ok = 0
for f in sys.argv[1:]:
    k, sd = map(int, re.search(r'k(\d+)_seed(\d+)', f).groups()); X, Y = data(300, k, 5, sd)
    for h in json.load(gzip.open(f, 'rt') if f.endswith('.gz') else open(f)):
        tot += 1; pi, e = h['pi'], h['e']
        good = sorted(pi) == list(range(300))
        w1, u1 = run(pi, X, Y, k); w2, _ = run([i for i in pi if i != e], X, Y, k)
        good = good and u1[e] and w1 == w2
        ok += good
print(json.dumps(dict(files=len(sys.argv) - 1, forgeries=tot, independently_verified=ok)))
