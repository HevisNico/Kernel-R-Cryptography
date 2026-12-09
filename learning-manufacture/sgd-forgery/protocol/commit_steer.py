"""Does energy steering (steer.py) survive a committed order?
For the first NREL candidate relations z (same candidate list and order as steer.py), build the steered
prefix p exactly as steer.py (out-of-support examples in ascending <u,T>, until <w0,T> + max E <= -|S1|/2).
Then for EVERY support member e (orienting z so that e is on the +1 side), search one committed order
   pi = p' + [e] + interleave(supp z \\ e) + rest,      p' in {p, p + random extras (NEXT variants)}
with replay(pi) == replay(pi \\ e) and e updating (exact DFS of commit.interleave, budget B), and verify
every success by exact replay of the full permutation. Reports deniable examples under commitment next
to the free-order union of steered planted supports.  Usage: python3 -I commit_steer.py seed NREL B NEXT      (measured: 40 30000 3)"""
import sys, os, json, random, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import commit
from commit import setup, verify, interleave
from plant import candidates
from plant import sim
n, k, s = 300, 75, 5
sd, NREL, B, NEXT = (int(a) for a in sys.argv[1:5])
X, Y, U = setup(n, k, s, sd); C = candidates(n, k, s, sd, 20)
def E(S): T = U[S].sum(0); return (int(T @ T) - s * len(S)) // 2
rg = random.Random(sd + 4242)
den = set(); found = []; st = dict(seed=sd, relations=min(NREL, len(C)), e_tried=0, e_silent_after_prefix=0,
                                    dfs_exhaustive=0, dfs_budget_out=0, committed_ok=0, relations_with_any=0)
for zi, z in enumerate(C[:NREL]):
    S1 = [i for i in range(n) if z[i] == 1]; S2 = [i for i in range(n) if z[i] == -1]
    T = U[S1].sum(0); out = [i for i in range(n) if z[i] == 0]
    need = max(E(S1), E(S2)); cs = sorted((int(U[i] @ T), i) for i in out if int(U[i] @ T) < 0)
    w0 = np.zeros(k, dtype=np.int64); p = []
    for _, i in cs:
        if int(w0 @ T) + need <= -len(S1) // 2: break
        if int(U[i] @ w0) < 1: w0 = w0 + U[i]
        p.append(i)
    rest_pool = [i for i in out if i not in set(p)]
    prefixes = [p] + [p + rg.sample(rest_pool, rg.randint(2, 20)) for _ in range(NEXT)]
    anyok = False
    for e in S1 + S2:
        zz = z if z[e] > 0 else -z
        P = [i for i in range(n) if zz[i] == 1 and i != e]; Q = [i for i in range(n) if zz[i] == -1]
        st["e_tried"] += 1; ok = False
        for pp in prefixes:
            w0, _ = sim(pp, X, Y, k)
            if int(U[e] @ w0) >= 1: st["e_silent_after_prefix"] += 1; continue
            o, exh, nodes = interleave(e, P, Q, w0, U, budget=B)
            st["dfs_exhaustive" if exh else "dfs_budget_out"] += 1
            if o is not None:
                tail = [i for i in out if i not in set(pp)]; rg.shuffle(tail)
                pi = pp + [e] + o + tail
                if verify(pi, e, X, Y, k, n):
                    ok = True; found.append(dict(e=int(e), rel=zi, prefix=len(pp), support=len(P) + len(Q) + 1, pi=[int(x) for x in pi])); break
        if ok: st["committed_ok"] += 1; den.add(e); anyok = True
    st["relations_with_any"] += anyok
    print(json.dumps(dict(rel=zi, sizes=(len(S1), len(S2)), prefix=len(p), deniable_so_far=len(den))), file=sys.stderr, flush=True)
st["deniable_examples_committed"] = len(den)
print(json.dumps(st), flush=True)
json.dump(found, open(f'commit_steer_found_k75_seed{sd}.json', 'w'))
