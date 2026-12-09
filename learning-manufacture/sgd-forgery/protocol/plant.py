"""Shared model for the protocol experiments, and a direct planting attempt by integer programming.

Synthetic model of ../sms/forgery_sms.py (format "synthetic"): n examples, each with s active binary
features out of k, labels from a random linear teacher; rows are drawn until n distinct (features,
label) pairs exist. Learner: hinge-loss SGD, batch size 1, learning rate 1, no bias, weights start at
0; an example updates when y * <w, x> < 1 and then adds u = y * x.

Helpers used by the other scripts:
  data(n, k, s, seed)          -> X (tuples of feature indices), Y (labels +-1)
  sim(seq, X, Y, k)            -> final weights, list of update flags (exact integer replay)
  all_update_order(S, ...)     -> randomised greedy order of S in which every member updates from w = 0
  load_kernels(n, k, s, seed, beta) -> reduced kernel vectors of the update matrix (kernels/, kergen.py)
  candidates(...)              -> {-1,0,1} kernel vectors: reduced vectors and sums/differences of two

Direct planting (main): for a target e, find a signed relation u_e + sum_P u = sum_Q u of minimum
support with HiGHS, then try to realise it as a one-epoch forgery planted before training.
Usage: python3 -I plant.py n k s seed ntargets tlim     (MINSUP=1 minimises the support)
"""
import sys, os, random, time, json
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
MINSUP = os.environ.get("MINSUP", "0") == "1"


def data(n, k, s, sd):
    rg = random.Random(sd); wt = [rg.gauss(0, 1) for _ in range(k)]
    rows = set(); X = []; Y = []
    while len(X) < n:
        T = tuple(sorted(rg.sample(range(k), s))); y = 1 if sum(wt[j] for j in T) >= 0 else -1
        if (T, y) in rows: continue
        rows.add((T, y)); X.append(T); Y.append(y)
    return X, Y


def sim(seq, X, Y, k):
    w = np.zeros(k, dtype=np.int64); up = []
    for i in seq:
        u = Y[i] * w[list(X[i])].sum() < 1
        if u: w[list(X[i])] += Y[i]
        up.append(u)
    return w, up


def all_update_order(S, X, Y, k, rg, tries=200):
    S = list(S)
    for _ in range(tries):
        rg.shuffle(S)
        w = np.zeros(k, dtype=np.int64); left = S[:]; out = []
        while left:
            ok = [i for i in left if Y[i] * w[list(X[i])].sum() < 1]
            if not ok: break
            i = rg.choice(ok); out.append(i); left.remove(i); w[list(X[i])] += Y[i]
        if not left: return out
    return None


def kernel_path(n, k, s, sd, beta):
    return os.path.join(HERE, "kernels", f"ker_n{n}_k{k}_s{s}_seed{sd}_b{beta}.npz")


def load_kernels(n, k, s, sd, beta):
    """Reduced kernel vectors (rows) and the {-1,0,1} ones among them, in reduction order."""
    ker = [z for z in np.load(kernel_path(n, k, s, sd, beta))["ker"].astype(np.int64)]
    pm1 = [z for z in ker if np.all(np.abs(z) <= 1)]
    return pm1, ker


def candidates(n, k, s, sd, beta):
    """{-1,0,1} relations: reduced vectors, then sums and differences of two reduced vectors,
    each normalised to a positive first entry, without repeats."""
    pm1, ker = load_kernels(n, k, s, sd, beta)
    cand = list(pm1)
    for a in range(len(ker)):
        for b in range(a + 1, len(ker)):
            for zz in (ker[a] + ker[b], ker[a] - ker[b]):
                if np.any(zz) and np.abs(zz).max() <= 1: cand.append(zz)
    seen = set(); C = []
    for z in cand:
        z = z if z[np.nonzero(z)[0][0]] > 0 else -z; key = z.tobytes()
        if key not in seen: seen.add(key); C.append(z)
    return C


def relation(X, Y, k, e, tlim, banned=()):
    from scipy.optimize import milp, LinearConstraint, Bounds
    from scipy.sparse import csr_matrix, hstack
    ids = [i for i in range(len(X)) if i != e and i not in banned]
    r, c, v = [], [], []
    for j, i in enumerate(ids):
        for f in X[i]: r.append(f); c.append(j); v.append(Y[i])
    A = csr_matrix((v, (r, c)), shape=(k, len(ids)))
    M = hstack([A, -A]).tocsr()             # A p - A q = -u_e
    ue = np.zeros(k); ue[list(X[e])] = Y[e]
    m = len(ids)
    D = hstack([csr_matrix(np.eye(m)), csr_matrix(np.eye(m))]).tocsr()   # p_i + q_i <= 1
    t0 = time.time()
    res = milp(c=(np.ones(2 * m) if MINSUP else np.zeros(2 * m)),
               constraints=[LinearConstraint(M, -ue, -ue), LinearConstraint(D, 0, 1)],
               integrality=np.ones(2 * m), bounds=Bounds(0, 1), options={"time_limit": tlim})
    dt = time.time() - t0
    if res.x is None: return None, None, dt, res.status
    P = [ids[j] for j in range(m) if res.x[j] > .5]; Q = [ids[j] for j in range(m) if res.x[m + j] > .5]
    return P, Q, dt, res.status


def main():
    n, k, s, sd, nt, tlim = (int(a) for a in sys.argv[1:7])
    X, Y = data(n, k, s, sd); rg = random.Random(sd + 77)
    order = list(range(n)); rg.shuffle(order); Vh, up = sim(order, X, Y, k)
    nup = int(sum(up))
    print(json.dumps(dict(n=n, k=k, s=s, seed=sd, honest_updates=nup, k_over_u=round(k / nup, 2))), flush=True)
    targets = rg.sample(range(n), nt); res = []
    for e in targets:
        rec = dict(e=e)
        P, Q, dt, st = relation(X, Y, k, e, tlim)
        rec["milp_s"] = round(dt, 2); rec["status"] = int(st)
        if P is None: rec["verdict"] = "no relation found"; print(json.dumps(rec)); res.append(rec); continue
        rec["support"] = 1 + len(P) + len(Q); rec["optimal"] = (st == 0)
        S1 = [e] + P; S2 = Q
        done = False
        for attempt in range(30):
            o1 = all_update_order(S1, X, Y, k, rg); o2 = all_update_order(S2, X, Y, k, rg)
            if o1 is None or o2 is None: continue
            rest = [i for i in range(n) if i not in set(S1) | set(S2)]; rg.shuffle(rest)
            R1 = o1 + rg.sample(S2, len(S2)) + rest
            R2 = o2 + rg.sample(S1[1:], len(S1) - 1) + rest
            w1, u1 = sim(R1, X, Y, k); w2, u2 = sim(R2, X, Y, k)
            if np.array_equal(w1, w2) and u1[R1.index(e)]:
                assert sorted(R1) == list(range(n)) and sorted(R2) == sorted(set(range(n)) - {e})
                rec["verdict"] = "PLANTED one-epoch forgery (certified)"; rec["epoch_updates"] = int(sum(u1)); done = True; break
        if not done: rec["verdict"] = "relation found, not realised"
        print(json.dumps(rec)); sys.stdout.flush(); res.append(rec)
    ok = sum(r["verdict"].startswith("PLANTED") for r in res)
    sup = [r["support"] for r in res if "support" in r]
    print(json.dumps(dict(summary=True, targets=nt, planted=ok, median_support=(sorted(sup)[len(sup) // 2] if sup else None))))


if __name__ == "__main__":
    main()
