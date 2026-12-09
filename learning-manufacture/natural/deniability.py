"""B1 on natural keys: which lived lessons are deniable?

Natural t = 1 learner (as in natural/): k = c*n distinct random 3-sets on n ports, a random lived
order, greedy packing P with union W. Every lesson meets W, so by lean/Deniability.lean a lived
lesson T is deniable iff W has an exact cover by the lessons inside W other than T.
Exact cover by Algorithm X (exhaustive, with a node budget; budget hits are reported).
Run: python3 deniability.py 30 2000000 > deniability.txt  (4 processes; seeds from (n, c)).
"""
import random, sys, time

def exact_cover(universe, sets, budget):
    """Return True/False, or None if the node budget is exhausted."""
    cols = {u: set() for u in universe}
    for i, s in enumerate(sets):
        for u in s: cols[u].add(i)
    nodes = [0]
    def search(cols):
        if not cols: return True
        nodes[0] += 1
        if nodes[0] > budget: raise TimeoutError
        c = min(cols, key=lambda u: len(cols[u]))
        for r in list(cols[c]):
            removed = []
            for u in sets[r]:
                for r2 in cols[u]:
                    for u2 in sets[r2]:
                        if u2 != u: cols[u2].discard(r2)
                removed.append((u, cols.pop(u)))
            if search(cols): return True
            for u, rows in reversed(removed):
                cols[u] = rows
                for r2 in rows:
                    for u2 in sets[r2]:
                        if u2 != u: cols[u2].add(r2)
        return False
    try:
        return search(cols)
    except TimeoutError:
        return None

def instance(n, c, rng):
    k = int(round(c * n)); L = set()
    while len(L) < k: L.add(tuple(sorted(rng.sample(range(n), 3))))
    L = list(L); order = L[:]; rng.shuffle(order)
    W = set(); P = []
    for T in order:
        if not W.intersection(T): P.append(T); W.update(T)
    inside = [T for T in L if W.issuperset(T)]
    return W, P, inside

def cell(args):
    n, c, reps, budget = args
    rng = random.Random(f"{n},{c}")
    t0 = time.time(); tot = den = und = unk = 0
    for _ in range(reps):
        W, P, inside = instance(n, c, rng)
        for T in P:
            r = exact_cover(sorted(W), [S for S in inside if S != T], budget)
            tot += 1
            if r is True: den += 1
            elif r is False: und += 1
            else: unk += 1
    return n, c, reps, tot, den, und, unk, time.time() - t0

def main(reps, budget):
    from multiprocessing import Pool
    cells = [(n, c, reps, budget) for n in (30, 60, 90, 120)
             for c in (2.0, 2.5, 3.0, 3.25, 3.5, 3.75, 4.0, 4.5, 5.0, 6.0)]
    with Pool(4) as pool:
        res = pool.map(cell, cells, chunksize=1)
    print("n    c     keys  lived lessons  deniable  undeniable  unresolved  deniable %  sec")
    for n, c, reps, tot, den, und, unk, sec in res:
        print(f"{n:<5}{c:<6}{reps:<6}{tot:<15}{den:<10}{und:<12}{unk:<12}{100*den/tot:<12.1f}{sec:.1f}")

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 30, int(sys.argv[2]) if len(sys.argv) > 2 else 2000000)
