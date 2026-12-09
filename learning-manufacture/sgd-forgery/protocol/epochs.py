"""Why several epochs do not compound. For each verified multi-epoch forgery (mc2.c dumps, mode 0:
E epochs carried over, run 1 with e, run 2 the same orders without e), record the epochs in which e
updates and the epochs after which both runs hold equal weights.
Usage: python3 -I epochs.py dump.jsonl [...]"""
import sys, json, collections
def epoch(seq, X, Y, w):
    up = {}
    for i in seq:
        m = Y[i] * sum(w[f] for f in X[i]); up[i] = m < 1
        if m < 1:
            for f in X[i]: w[f] += Y[i]
    return up
out = {}
for fn in sys.argv[1:]:
    for line in open(fn):
        d = json.loads(line)
        if not d.get('E') or d['E'] < 2 or d['mode'] != 0: continue
        X = [tuple(x) for x in d['X']]; Y = d['Y']; k = d['k']; n = len(X)
        v = list(map(int, d['line'].split())); e, E = v[0], v[1]
        P = [v[2 + j * n: 2 + (j + 1) * n] for j in range(E)]
        w1 = [0] * k; w2 = [0] * k; ups = []; eq = []
        for p in P:
            ups.append(epoch(p, X, Y, w1)[e]); epoch([i for i in p if i != e], X, Y, w2); eq.append(w1 == w2)
        c = out.setdefault('legal' if len(set(zip(X, Y))) == n else 'with_duplicates', collections.Counter())
        c['forgeries'] += 1
        c['e_updates_in_epoch_1_only'] += ups[0] and not any(ups[1:])
        c['equal_from_epoch_1_on'] += all(eq)
        c['epoch_1_only_and_equal_from_epoch_1'] += ups[0] and not any(ups[1:]) and all(eq)
print(json.dumps(out))
