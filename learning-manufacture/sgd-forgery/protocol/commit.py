"""Committed-order test of planted forgeries (hinge SGD, lr 1, threshold 1, one epoch).

Under commitment the only accepted history after unlearning e is the committed order pi with e removed.
A forgery is one order pi (all n examples, each once) such that
    (a) e updates at its position in replay(pi), and
    (b) replay(pi) and replay(pi minus e) end at identical weights.
Structure: pi = a + [e] + b. Both runs share the prefix a (same weights w0). After e, run 1 holds
w0 + u_e, run 2 holds w0. Let d = w1 - w2 (starts u_e). An element of b is
   neutral   : same fate in both runs (d unchanged),
   P-move    : updates in run 1 only (d += u_i),
   Q-move    : updates in run 2 only (d -= u_i).
(b) holds iff d = 0 at the end, i.e. z = 1_{e}+1_P-1_Q is a {-1,0,1} kernel vector through e and the
moves can be interleaved in ONE shared order. Once d = 0 the runs coincide forever (tail is free).

realise(z): exact DFS over interleavings of supp(z)\\{e} after e (no neutral elements inside), memo on
the used set (it determines both weights), for several common prefixes a. Every success is re-verified
by exact replay of the full pi. Certificates go to commit_found_k<k>_seed<seed>_b<beta><TAG>.json.
Usage: python3 -I commit.py n k s seed beta
Effort: NZ relations per e (default 4), NPREF random prefixes of length PMIN..PMAX (default 2, 5..60),
TGT = size of a fixed random sample of covered examples (default: all). High effort: TGT=60 NZ=8 NPREF=12
PMIN=3 PMAX=40."""
import sys, os, json, random, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from plant import data, sim, candidates

def setup(n, k, s, sd):
    X, Y = data(n, k, s, sd)
    U = np.zeros((n, k), dtype=np.int64)
    for i, (x, y) in enumerate(zip(X, Y)): U[i, list(x)] = y
    return X, Y, U

def verify(pi, e, X, Y, k, n):
    assert sorted(pi) == list(range(n))
    w1, u1 = sim(pi, X, Y, k)
    if not u1[pi.index(e)]: return False
    w2, _ = sim([i for i in pi if i != e], X, Y, k)
    return bool(np.array_equal(w1, w2))

MAXDEPTH = 0
def interleave(e, P, Q, w0, U, budget=100000):
    """Exact search: an order of P u Q after e using P-moves / Q-moves only (memo on used set, which
    determines both weight vectors). Returns (order or None, exhaustive?, nodes)."""
    items = list(P) + list(Q); m = len(items)
    Ui = U[items]; G = Ui @ Ui.T
    isP = np.array([1] * len(P) + [0] * len(Q), bool)
    M1 = Ui @ (w0 + U[e]); M2 = Ui @ w0
    global MAXDEPTH
    MAXDEPTH = 0
    dead = set(); nodes = [0]; out = []
    full = (1 << m) - 1
    def rec(mask, used, M1, M2):
        if mask == full: return True
        if mask in dead: return False
        nodes[0] += 1
        global MAXDEPTH
        MAXDEPTH = max(MAXDEPTH, len(out))
        if nodes[0] > budget: raise TimeoutError
        a = M1 < 1; b = M2 < 1
        rem = ~used
        # bound pruning: future M1 moves only by remaining P items, future M2 only by remaining Q items
        GP = G[:, rem & isP]; GQ = G[:, rem & ~isP]
        lo1 = M1 + np.minimum(GP, 0).sum(1); hi1 = M1 + np.maximum(GP, 0).sum(1)
        lo2 = M2 + np.minimum(GQ, 0).sum(1); hi2 = M2 + np.maximum(GQ, 0).sum(1)
        # a remaining P item needs some time with M1 < 1 <= M2; a Q item needs M2 < 1 <= M1
        badP = rem & isP & ((lo1 >= 1) | (hi2 < 1))
        badQ = rem & ~isP & ((lo2 >= 1) | (hi1 < 1))
        if badP.any() or badQ.any():
            dead.add(mask); return False
        cand = np.nonzero(~used & ((isP & a & ~b) | (~isP & b & ~a)))[0]
        # Q-items that can never again be silent in run 1 / P-items ... (no cheap bound; plain DFS)
        for j in cand:
            used[j] = True; out.append(items[j])
            if isP[j]: r = rec(mask | 1 << int(j), used, M1 + G[j], M2)
            else: r = rec(mask | 1 << int(j), used, M1, M2 + G[j])
            if r: return True
            used[j] = False; out.pop()
        dead.add(mask); return False
    try:
        ok = rec(0, np.zeros(m, bool), M1, M2); return (out[:] if ok else None), True, nodes[0]
    except TimeoutError:
        return None, False, nodes[0]

def first_moves(e, P, Q, w0, U):
    w1 = w0 + U[e]; w2 = w0
    return sum(1 for i in P if U[i] @ w1 < 1 <= U[i] @ w2) + sum(1 for i in Q if U[i] @ w2 < 1 <= U[i] @ w1)

NZ = int(os.environ.get('NZ', 4)); NPREF = int(os.environ.get('NPREF', 2))
PMIN = int(os.environ.get('PMIN', 5)); PMAX = int(os.environ.get('PMAX', 60)); TGT = int(os.environ.get('TGT', 0))
def main():
    n, k, s, sd, beta = (int(a) for a in sys.argv[1:6])
    X, Y, U = setup(n, k, s, sd); rg = random.Random(sd + 101)
    C = candidates(n, k, s, sd, beta)
    cov = sorted(set(i for z in C for i in np.nonzero(z)[0]))
    st = dict(n=n, k=k, s=s, seed=sd, beta=beta, candidates=len(C), coverable=len(cov), committed_planted=0,
              pairs_tried=0, pairs_exhausted=0, pairs_no_first_move=0, pairs_e_silent_prefix=0, max_depth_frac=[])
    found = []
    if TGT: cov = random.Random(99).sample(cov, min(TGT, len(cov)))
    for e in cov:
        zs = [z if z[e] > 0 else -z for z in C if z[e] != 0][:NZ]
        done = False
        for z in zs:
            P = [i for i in range(n) if z[i] == 1 and i != e]; Q = [i for i in range(n) if z[i] == -1]
            out = [i for i in range(n) if z[i] == 0]
            prefixes = [[]]
            nb = [i for i in out if any(Y[i] != Y[j] and set(X[i]) & set(X[j]) for j in [e] + P + Q)]
            prefixes.append(rg.sample(nb, len(nb)))
            for _ in range(NPREF):
                for _t in range(30):          # resample until e is not silenced by the prefix
                    pp = rg.sample(out, rg.randint(PMIN, PMAX))
                    if U[e] @ sim(pp, X, Y, k)[0] < 1: break
                prefixes.append(pp)
            for p in prefixes:
                w0, _ = sim(p, X, Y, k)
                st["pairs_tried"] += 1
                if U[e] @ w0 >= 1: st["pairs_e_silent_prefix"] += 1; continue
                if first_moves(e, P, Q, w0, U) == 0: st["pairs_no_first_move"] += 1; st["pairs_exhausted"] += 1; continue
                o, exh, nodes = interleave(e, P, Q, w0, U, budget=30000)
                st['max_depth_frac'].append(MAXDEPTH / (len(P) + len(Q)))
                st["pairs_exhausted"] += exh
                if o is not None:
                    rest = [i for i in out if i not in set(p)]; rg.shuffle(rest)
                    pi = p + [e] + o + rest
                    if verify(pi, e, X, Y, k, n):
                        st["committed_planted"] += 1; found.append(dict(e=int(e), support=len(P) + len(Q) + 1, prefix=len(p), pi=[int(x) for x in pi])); done = True; break
                    else: st.setdefault("verify_fail", 0); st["verify_fail"] += 1
            if done: break
        print(json.dumps(dict(e=int(e), done=done, planted=st['committed_planted'], tried=st['pairs_tried'], exh=st['pairs_exhausted'], nofirst=st['pairs_no_first_move'])), file=sys.stderr, flush=True)
    md = sorted(st.pop("max_depth_frac")); st["deepest_frac_median"] = round(md[len(md)//2], 3) if md else None; st["deepest_frac_max"] = round(md[-1], 3) if md else None
    print(json.dumps(st), flush=True)
    json.dump(found, open(f'commit_found_k{k}_seed{sd}_b{beta}' + os.environ.get('TAG', '') + '.json', 'w'))

if __name__ == "__main__":
    main()
