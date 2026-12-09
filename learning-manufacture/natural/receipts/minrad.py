"""Exact minimum denial radius on natural keys (same instances as natural/deniability.py).
r(T) = min over exact covers P' of W by inside lessons other than T of |P' \\ P|  (= |P \\ P'|).
Branch and bound Algorithm X, cost = number of non-writer lessons used.  Also records |P|.
Run: python3 -I minrad.py > minrad.txt  (10 keys per cell, node budget 3,000,000)."""
import random, sys, time
from multiprocessing import Pool

def instance(n, c, rng):
    k = int(round(c * n)); L = set()
    while len(L) < k: L.add(tuple(sorted(rng.sample(range(n), 3))))
    L = list(L); order = L[:]; rng.shuffle(order)
    W = set(); P = []
    for T in order:
        if not W.intersection(T): P.append(T); W.update(T)
    inside = [T for T in L if W.issuperset(T)]
    return W, P, inside

def minrad(W, sets, cost, budget):
    cols = {u: set() for u in W}
    for i, s in enumerate(sets):
        for u in s: cols[u].add(i)
    best = [10**9]; nodes = [0]
    def search(cols, cur):
        if cur >= best[0]: return
        if not cols: best[0] = cur; return
        nodes[0] += 1
        if nodes[0] > budget: raise TimeoutError
        c = min(cols, key=lambda u: len(cols[u]))
        for r in sorted(cols[c], key=lambda r: cost[r]):
            removed = []
            for u in sets[r]:
                for r2 in cols[u]:
                    for u2 in sets[r2]:
                        if u2 != u: cols[u2].discard(r2)
                removed.append((u, cols.pop(u)))
            search(cols, cur + cost[r])
            for u, rows in reversed(removed):
                cols[u] = rows
                for r2 in rows:
                    for u2 in sets[r2]:
                        if u2 != u: cols[u2].add(r2)
    try:
        search(cols, 0); return best[0] if best[0] < 10**9 else None, True
    except TimeoutError:
        return (best[0] if best[0] < 10**9 else None), False

def job(a):
    n, c, keys = a
    rng = random.Random(f"minrad,{n},{c}")
    rows = []
    for _ in range(keys):
        W, P, inside = instance(n, c, rng)
        Ps = set(P)
        for T in P:
            sets = [S for S in inside if S != T]
            cost = [0 if S in Ps else 1 for S in sets]
            r, exact = minrad(W, sets, cost, (int(sys.argv[2]) if len(sys.argv) > 2 else 3000000))
            rows.append((len(P), r, exact))
    return n, c, rows

if __name__ == "__main__":
    reps = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    jobs = [(n, c, reps) for c in (3.0, 3.5) for n in (30, 60, 90)] + \
           [(n, c, reps) for c in (4.0, 5.0, 6.0) for n in (30, 60)]
    with Pool(4) as pool:
        for n, c, rows in pool.imap(job, jobs):
            den = [(p, r) for p, r, e in rows if r is not None and e]
            und = sum(1 for p, r, e in rows if r is None and e)
            to = sum(1 for p, r, e in rows if not e)
            if den:
                rs = sorted(r for p, r in den); fr = sorted(r / p for p, r in den)
                med = rs[len(rs)//2]; mfr = fr[len(fr)//2]
                print(f"c={c} n={n} lived={len(rows)} deniable={len(den)} undeniable={und} timeout={to} "
                      f"|P|~{sum(p for p,r in den)/len(den):.1f} r: min={rs[0]} med={med} max={rs[-1]} "
                      f"r/|P|: min={fr[0]:.2f} med={mfr:.2f} denials with r<=3: {sum(1 for r in rs if r<=3)}", flush=True)
            else:
                print(f"c={c} n={n} lived={len(rows)} deniable=0 undeniable={und} timeout={to}", flush=True)
