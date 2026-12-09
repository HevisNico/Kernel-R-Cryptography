"""Write an instance (same generator as plant.data, plus the teacher) in the input format of mc.c / mc2.c.
Usage: python3 -I gen.py n k s seed out [ntargets]     (ntargets: a fixed random sample of targets)"""
import sys, random, json
def data(n, k, s, sd):
    rg = random.Random(sd); wt = [rg.gauss(0, 1) for _ in range(k)]
    rows = set(); X = []; Y = []
    while len(X) < n:
        T = tuple(sorted(rg.sample(range(k), s))); y = 1 if sum(wt[j] for j in T) >= 0 else -1
        if (T, y) in rows: continue
        rows.add((T, y)); X.append(T); Y.append(y)
    return X, Y, wt
def write(path, X, Y, k, targets):
    with open(path, 'w') as f:
        f.write(f"{len(X)} {k}\n")
        for x, y in zip(X, Y): f.write(f"{y} {len(x)} " + " ".join(map(str, x)) + "\n")
        f.write(f"{len(targets)} " + " ".join(map(str, targets)) + "\n")
if __name__ == "__main__":
    n, k, s, sd = map(int, sys.argv[1:5]); X, Y, _ = data(n, k, s, sd)
    tg = list(range(n))
    if len(sys.argv) > 6: tg = sorted(random.Random(sd + 99).sample(tg, int(sys.argv[6])))
    write(sys.argv[5], X, Y, k, tg)
