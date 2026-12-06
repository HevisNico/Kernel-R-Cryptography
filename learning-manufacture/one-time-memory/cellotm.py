"""Learning-matter adversary: full port access to ONE cell holding a key pair (k0,k1).
A query = any non-empty subset S of the cell's ports; response = fire iff sum_S g >= th; if silent, +1 on S (cap C).
Search all preset tables g(k0,k1) for a cell that is a one-time memory against every adaptive query strategy:
honest queries S0,S1 reveal k0,k1; no strategy ever learns anything about the second key once one is revealed,
and the first informative response depends on a single key."""
import itertools, sys
from functools import lru_cache
P, C, TH = int(sys.argv[1]), int(sys.argv[2]), [int(x) for x in sys.argv[3].split(",")]
KEYS = [(0,0),(0,1),(1,0),(1,1)]
Ss = [S for r in range(1,P+1) for S in itertools.combinations(range(P), r)]
def q(g, S, th):
    s = sum(g[p] for p in S)
    if s >= th: return 1, g
    g = list(g)
    for p in S:
        if g[p] < C: g[p] += 1
    return 0, tuple(g)
def safe(table, th):
    @lru_cache(None)
    def rec(ks, states, rev):
        # ks: tuple of consistent keys; states: tuple aligned; rev: None or revealed coordinate
        for S in Ss:
            res = [q(st, S, th) for st in states]
            resp = [r for r,_ in res]; new = [g for _,g in res]
            groups = {}
            for k, r, g in zip(ks, resp, new): groups.setdefault(r, []).append((k, g))
            if len(groups) > 1:
                if rev is None:
                    # response must be a function of k_b for some b (single oracle query)
                    ok = [b for b in (0,1) if all(len({r for k,r in zip(ks,resp) if k[b]==v}) <= 1 for v in (0,1))]
                    if not ok: return False
                    nrev = ok[0] if len(ok) == 1 else None  # if it depends on both equally? cannot: then fails
                    # if both b satisfy, response is function of k0 and of k1 separately -> e.g. ks restricted; choose each
                    cands = ok
                else:
                    if not all(len({r for k,r in zip(ks,resp) if k[rev]==v}) <= 1 for v in (0,1)): return False
                    cands = [rev]
            else:
                cands = [rev]
            changed = any(a != b for a, b in zip(states, new))
            if not changed and len(groups) == 1: continue
            for r, items in groups.items():
                nks = tuple(k for k,_ in items); nst = tuple(g for _,g in items)
                if not any(rec(nks, nst, c) for c in cands): return False
        return True
    return rec(tuple(KEYS), tuple(table[k] for k in KEYS), None)
def honest(table, th):
    hs = {0: [], 1: []}
    for S in Ss:
        resp = [q(table[k], S, th)[0] for k in KEYS]
        for b in (0,1):
            if all(r == (k[b]) for r, k in zip(resp, KEYS)) or all(r == 1-(k[b]) for r, k in zip(resp, KEYS)):
                hs[b].append(S)
    return hs
found = 0; tried = 0
vals = list(itertools.product(range(C+1), repeat=P))
for th in TH:
    for t in itertools.product(vals, repeat=4):
        table = dict(zip(KEYS, t)); tried += 1
        h = honest(table, th)
        if not h[0] or not h[1]: continue
        if safe(table, th):
            found += 1
            if found <= 5: print("FOUND th", th, table, "honest", h)
print("P", P, "C", C, "tried", tried, "found", found)
