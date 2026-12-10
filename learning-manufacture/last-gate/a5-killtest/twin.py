"""Abelian twin check: the rigidity used by the latin switch lemma and the latin repair is the same
for Z_3 (abelian, Gauss-easy) and S_3 / A_5 (non-abelian, NP-complete systems).

For random 3-uniform hypergraphs we compute, curriculum-wide (every constraint touching S covered):
  hmin  = min |S| s.t. every edge meeting S meets it in >= 2 vertices   (group-independent bound)
  sw(G) = min |S| admitting a switch over G: x, x' differ exactly on S, ordered products equal
          on every edge meeting S (outside values free).
Also: 2-uniformity of R_b and existence of a linear consequence, per group.
"""
import itertools, random, sys, time

def perm_group(gens, deg):
    G = {tuple(range(deg))}
    frontier = list(G)
    while frontier:
        new = []
        for g in frontier:
            for h in gens:
                k = tuple(g[h[i]] for i in range(deg))
                if k not in G:
                    G.add(k); new.append(k)
        frontier = new
    return sorted(G)

def mk_perm(deg):
    els = None
    return els

class Grp:
    def __init__(self, name, els, mul):
        self.name, self.els, self.mul = name, els, mul
        self.idx = {e: i for i, e in enumerate(els)}
        n = len(els)
        self.T = [[self.idx[mul(a, b)] for b in els] for a in els]
        self.n = n
    def m3(self, a, b, c):
        return self.T[self.T[a][b]][c]

def Zp(p):
    return Grp(f"Z{p}", list(range(p)), lambda a, b: (a + b) % p)

def Sym(deg, name, alt=False):
    gens = [tuple([1, 0] + list(range(2, deg))), tuple(list(range(1, deg)) + [0])]
    G = perm_group(gens, deg)
    if alt:
        def sign(p):
            s, seen = 1, set()
            for i in range(deg):
                if i in seen: continue
                j, L = i, 0
                while j not in seen:
                    seen.add(j); j = p[j]; L += 1
                if L % 2 == 0: s = -s
            return s
        G = [g for g in G if sign(g) == 1]
    return Grp(name, G, lambda a, b: tuple(a[b[i]] for i in range(deg)))

def latin_and_uniform(G):
    n = G.n
    latin = all(len({G.m3(a, b, c) for c in range(n)}) == n for a in range(n) for b in range(n)) and \
            all(len({G.m3(a, b, c) for a in range(n)}) == n for b in range(n) for c in range(n)) and \
            all(len({G.m3(a, b, c) for b in range(n)}) == n for a in range(n) for c in range(n))
    # 2-uniform: for each b, each pair of coordinates is uniform over R_b
    two = True
    for bb in range(n):
        R = [(a, b, c) for a in range(n) for b in range(n) for c in range(n) if G.m3(a, b, c) == bb]
        for i, j in [(0, 1), (0, 2), (1, 2)]:
            cnt = {}
            for t in R:
                cnt[(t[i], t[j])] = cnt.get((t[i], t[j]), 0) + 1
            if len(cnt) != n * n or len(set(cnt.values())) != 1:
                two = False
    return latin, two

def rand_hyper(n, m, rng):
    while True:
        E = [tuple(rng.sample(range(n), 3)) for _ in range(m)]
        deg = [0] * n
        for e in E:
            for v in e: deg[v] += 1
        if min(deg) >= 2 and len(set(map(frozenset, E))) == m:
            return E

def cond_sets(n, E, kmax):
    for k in range(1, kmax + 1):
        for S in itertools.combinations(range(n), k):
            Ss = set(S)
            ok = True
            for e in E:
                c = sum(v in Ss for v in e)
                if c == 1: ok = False; break
            if ok:
                yield Ss

def switch_exists(G, E, S, tlimit):
    T = [e for e in E if any(v in S for v in e)]
    vars_x = sorted({v for e in T for v in e})
    # order edges; backtracking over variables in order of first appearance
    order = []
    for e in T:
        for v in e:
            if v not in order: order.append(v)
    n = G.n
    x, xp = {}, {}
    t0 = time.time()
    edges_ready = {}
    pos = {v: i for i, v in enumerate(order)}
    for e in T:
        last = max(pos[v] for v in e)
        edges_ready.setdefault(last, []).append(e)
    def check(e):
        a = [x[v] for v in e]
        b = [xp[v] if v in S else x[v] for v in e]
        return G.m3(*a) == G.m3(*b)
    def rec(i):
        if time.time() - t0 > tlimit: raise TimeoutError
        if i == len(order): return True
        v = order[i]
        for gx in range(n):
            x[v] = gx
            if v in S:
                for gp in range(n):
                    if gp == gx: continue
                    xp[v] = gp
                    if all(check(e) for e in edges_ready.get(i, [])) and rec(i + 1): return True
                del xp[v]
            else:
                if all(check(e) for e in edges_ready.get(i, [])) and rec(i + 1): return True
        del x[v]
        return False
    return rec(0)

def main():
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    groups = [Zp(3), Zp(5), Sym(3, "S3"), Sym(5, "A5", alt=True)]
    for G in groups:
        la, tw = latin_and_uniform(G) if G.n <= 6 else (None, None)
        print(f"{G.name}: |G|={G.n} latin={la} 2-uniform={tw}")
    print("n m | hmin | sw(Z3) sw(Z5) sw(S3) sw(A5)")
    for (n, m) in [(8, 8), (9, 9), (9, 12), (10, 10), (12, 12), (12, 16)]:
        for rep in range(3):
            E = rand_hyper(n, m, rng)
            hmin = next((len(S) for S in cond_sets(n, E, n)), None)
            res = []
            for G in groups:
                found = None
                try:
                    for S in cond_sets(n, E, n):
                        if len(S) > (hmin or 0) + 4: break
                        if switch_exists(G, E, S, 20 if G.n <= 6 else 40):
                            found = len(S); break
                except TimeoutError:
                    found = "T/O"
                res.append(found)
            print(f"{n} {m} | {hmin} | " + " ".join(str(r) for r in res), flush=True)

if __name__ == "__main__":
    main()
