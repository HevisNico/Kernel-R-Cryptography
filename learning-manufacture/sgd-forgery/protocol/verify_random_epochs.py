"""Independent pure-Python verifier for multi-order dumps (mc2.c). Each line: committed dataset X,Y,k,
mode, and 'e E pi_1..pi_E'. mode 0: E epochs carried over, with e vs same orders without e; claim: e
updated at least once and final weights equal. mode 1: E audits each from w=0; claim: every audit ends equal
and e updated in at least one. Also counts the datasets without exact duplicate rows.
Usage: python3 -I verify_random_epochs.py adump_*_E*.txt"""
import sys, json
def epoch(seq, X, Y, w):
    upd = {}
    for i in seq:
        m = Y[i] * sum(w[f] for f in X[i]); upd[i] = m < 1
        if m < 1:
            for f in X[i]: w[f] += Y[i]
    return upd
tot = ok = legal = 0
for fn in sys.argv[1:]:
    for line in open(fn):
        d = json.loads(line)
        if not d.get('E'): continue
        X = [tuple(x) for x in d['X']]; Y = d['Y']; k = d['k']; n = len(X)
        v = list(map(int, d['line'].split())); e, E = v[0], v[1]; P = [v[2 + j * n: 2 + (j + 1) * n] for j in range(E)]
        assert E == d['E']
        good = all(sorted(p) == list(range(n)) for p in P); up = False; tot += 1
        legal += len(set(zip(X, Y))) == n
        if d['mode'] == 0:
            w1 = [0] * k; w2 = [0] * k
            for p in P:
                up |= epoch(p, X, Y, w1)[e]; epoch([i for i in p if i != e], X, Y, w2)
            good = good and up and w1 == w2
        else:
            for p in P:
                w1 = [0] * k; w2 = [0] * k
                up |= epoch(p, X, Y, w1)[e]; epoch([i for i in p if i != e], X, Y, w2)
                good = good and w1 == w2
            good = good and up
        ok += good
print(json.dumps(dict(claimed=tot, verified=ok, legal_datasets=legal)))
