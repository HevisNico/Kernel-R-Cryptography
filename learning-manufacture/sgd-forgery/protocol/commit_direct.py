"""Direct attack on the committed game, no lattice: search one shared order after e.
State after prefix a and e: (w1, w2) with d = w1 - w2 = u_e. Moves from the unused examples:
P (updates in run 1 only), Q (run 2 only), N (updates in both: shifts both margins, d unchanged).
Beam search on |d|^2 (+ penalty for N moves), dedup on used set; success iff d = 0, then the tail is
free. Every success is verified by exact replay of the full order pi.
Usage: python3 -I commit_direct.py n k s seed ntargets beam depth nprefix"""
import sys, os, json, random, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from plant import sim
from commit import setup, verify

BEST = [10**9]
def attack(e, p, X, Y, U, k, n, beam, depth, rg):
    w0, _ = sim(p, X, Y, k)
    if U[e] @ w0 >= 1: return None, "e_silent"
    used0 = frozenset(p) | {e}
    states = [(0.0, w0 + U[e], w0.copy(), used0, [])]
    seen = {used0}
    for dep in range(depth):
        nxt = []
        for _, w1, w2, used, seq in states:
            M1 = U @ w1; M2 = U @ w2
            free = np.ones(n, bool); free[list(used)] = False
            d = w1 - w2
            for i in np.nonzero(free)[0]:
                a, b = M1[i] < 1, M2[i] < 1
                if a and not b: nw1, nw2 = w1 + U[i], w2
                elif b and not a: nw1, nw2 = w1, w2 + U[i]
                elif a and b: nw1, nw2 = w1 + U[i], w2 + U[i]
                else: continue
                nu = used | {int(i)}
                if nu in seen: continue
                seen.add(nu)
                nd = nw1 - nw2; BEST[0] = min(BEST[0], int(nd @ nd)); sc = float(nd @ nd) + 0.3 * (a and b) * 1 + rg.random() * 0.5
                ns = seq + [int(i)]
                if not nd.any():
                    rest = [j for j in range(n) if j not in nu]; rg.shuffle(rest)
                    return p + [e] + ns + rest, "found"
                nxt.append((sc, nw1, nw2, nu, ns))
        if not nxt: return None, "stuck"
        nxt.sort(key=lambda t: t[0]); states = nxt[:beam]
    return None, "depth"

def main():
    n, k, s, sd, nt, beam, depth, npref = (int(a) for a in sys.argv[1:9])
    X, Y, U = setup(n, k, s, sd); rg = random.Random(sd * 7 + 3)
    targets = list(range(n)) if nt >= n else rg.sample(range(n), nt)
    stat = dict(n=n, k=k, seed=sd, targets=len(targets), beam=beam, depth=depth, found=0, verified=0, reasons={})
    hits = []
    mins = []
    for e in targets:
        BEST[0] = 10**9
        prefixes = [[]] + [rg.sample([i for i in range(n) if i != e], rg.randint(10, 80)) for _ in range(npref)]
        for p in prefixes:
            pi, why = attack(e, p, X, Y, U, k, n, beam, depth, rg)
            stat["reasons"][why] = stat["reasons"].get(why, 0) + 1
            if pi is not None:
                stat["found"] += 1
                ok = verify(pi, e, X, Y, k, n); stat["verified"] += ok
                if ok: hits.append(dict(e=e, prefix=len(p), pi=pi))
                break
        mins.append(BEST[0])
    ms = sorted(mins); stat['min_d2_median'] = ms[len(ms)//2]; stat['min_d2_hist'] = {str(v): ms.count(v) for v in sorted(set(ms))}
    print(json.dumps(stat), flush=True)
    json.dump(hits, open(f'commit_direct_hits_k{k}_seed{sd}.json', 'w'))

if __name__ == "__main__":
    main()
