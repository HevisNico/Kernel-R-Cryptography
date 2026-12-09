"""Gadget detector on a committed dataset alone (target unknown).
D4 = number of 2-vs-2 signed relations u_a + u_b = u_c + u_d among distinct rows (pair-sum collisions).
D6 (optional, --d6) = number of 3-vs-3 relations u_a+u_b+u_c = u_d+u_e+u_f with the six rows distinct
 (triple-sum collisions, excluding collisions explained by a shared row).
Usage: python3 -I detect.py honest n k seed [--d6]   |   python3 -I detect.py file datasets.jsonl [--d6]"""
import sys, json, itertools, collections
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from gen import data
def key(rows):
    c = collections.Counter()
    for x, y in rows:
        for f in x: c[f] += y
    return tuple(sorted((f, v) for f, v in c.items() if v))
def d4(X, Y):
    D = collections.defaultdict(list); n = len(X)
    for i in range(n):
        for j in range(i + 1, n): D[key([(X[i], Y[i]), (X[j], Y[j])])].append((i, j))
    cnt = 0; rows = set()
    for v in D.values():
        for (a, b), (c, d) in itertools.combinations(v, 2):
            if len({a, b, c, d}) == 4: cnt += 1; rows |= {a, b, c, d}
    return cnt, rows
def d6(X, Y):
    D = collections.defaultdict(list); n = len(X)
    for t in itertools.combinations(range(n), 3): D[key([(X[i], Y[i]) for i in t])].append(t)
    cnt = 0
    for v in D.values():
        if len(v) > 1:
            for s, t in itertools.combinations(v, 2):
                if not set(s) & set(t): cnt += 1
    return cnt
if __name__ == "__main__":
    use6 = '--d6' in sys.argv
    if sys.argv[1] == 'honest':
        n, k, sd = map(int, sys.argv[2:5]); X, Y, _ = data(n, k, 5, sd)
        c4, _ = d4(X, Y); out = dict(kind='honest', n=n, k=k, seed=sd, d4=c4)
        if use6: out['d6'] = d6(X, Y)
        print(json.dumps(out))
    else:
        for line in open(sys.argv[2]):
            d = json.loads(line); X = [tuple(x) for x in d['X']]; Y = d['Y']
            c4, rows = d4(X, Y); n0 = d['n']
            out = dict(kind='A', n=n0, k=d['k'], seed=d['seed'], strat=d['strat'], c=d['c'], e=d['e'], d4=c4,
                       e_in_relation=d['e'] in rows, crafted_in_relation=any(r >= n0 for r in rows))
            if use6: out['d6'] = d6(X, Y)
            print(json.dumps(out))
