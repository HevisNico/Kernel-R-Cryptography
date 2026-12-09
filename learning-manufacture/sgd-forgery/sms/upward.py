"""Upward forgery: can a trace written in irreversible matter be hidden by writing more?

Setting (forgery_sms.py): hinge-loss SGD, learning rate 1, binary features, one epoch. In an irreversible
substrate a signed weight is a differential pair of counters that can only grow: P_f counts the +1
updates on feature f and N_f the -1 updates (w = P - N). Reading the body gives (P, N), not only w.

For an honest writer e, with honest counters (P, N):
  exact (P,N) forgery   some S in D - {e} has sum over positive S of x = P and over negative S of x = N
                        (count condition, integer program; necessary for an exact forgery of (P, N));
  upward forgery        an order of examples of D - {e}, each updating when presented, whose counters
                        (P', N') satisfy P' >= P and N' >= N. With only irreversibility (no write
                        seal), a cheater who trained with e writes the body up to (P', N') and shows that
                        history as witness: the body then reads as a state reached without e.
Any upward any-sequence witness extends to a one-epoch witness over D - {e}: present the rest after it;
counters only grow. Verdicts for upward forgery:
  UP-U0  impossible by counting: even all of D - {e} has fewer +1 (or -1) examples with f than P_f (N_f);
  UP-D   found (greedy search, verified by exact simulation over one epoch of D - {e});
  UP-Q   not found by the search (undecided).
Usage: upward.py --run RUN.jsonl [--data PATHS] [--restarts 200] [--tlim 20]
"""
import argparse, json, os, random, sys, time
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import csr_matrix
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import forgery_sms as F

def counters(seq, X, Y, nfeat):
    w = np.zeros(nfeat, dtype=np.int64); P = np.zeros(nfeat, dtype=np.int64); N = np.zeros(nfeat, dtype=np.int64)
    upd = []
    for i in seq:
        f = list(X[i]); u = Y[i] * w[f].sum() < 1
        if u:
            w[f] += Y[i]
            if Y[i] > 0: P[f] += 1
            else: N[f] += 1
        upd.append(bool(u))
    return P, N, upd

def port_continuation(P, N, T_P, T_N, max_steps=200000):
    """Single-port cheat: starting from the honest body (counters P, N, weights P - N), present lessons
    of the cheater's choice (any feature set, any label) through the learning rule only, to reach the
    counters (T_P, T_N) of an e-free witness exactly. Greedy: a +1 lesson on deficient P features whose
    weights sum below 1 (ascending weights), or a -1 lesson on deficient N features whose weights sum above
    -1. Every step is a genuine update of the rule y <w, x> < 1. Returns (reached, lessons)."""
    Pc, Nc = P.copy(), N.copy(); w = Pc - Nc; steps = 0
    while steps < max_steps:
        dP = np.flatnonzero(Pc < T_P); dN = np.flatnonzero(Nc < T_N)
        if len(dP) == 0 and len(dN) == 0: return True, steps
        moved = False
        if len(dP):
            F = []; s = 0
            for f in dP[np.argsort(w[dP], kind="stable")]:
                if s + w[f] < 1: F.append(f); s += w[f]
            if F and s < 1:
                w[F] += 1; Pc[F] += 1; steps += 1; moved = True
        if len(dN):
            F = []; s = 0
            for f in dN[np.argsort(-w[dN], kind="stable")]:
                if -(s + w[f]) < 1: F.append(f); s += w[f]
            if F and -s < 1:
                w[F] -= 1; Nc[F] += 1; steps += 1; moved = True
        if not moved: return False, steps
    return False, steps

def exact_pn(P, N, X, Y, e, nfeat, tlim):
    ids = [i for i in range(len(X)) if i != e and X[i]]
    rows, cols = [], []
    for j, i in enumerate(ids):
        for f in X[i]: rows.append(f + (0 if Y[i] > 0 else nfeat)); cols.append(j)
    A = csr_matrix((np.ones(len(rows)), (rows, cols)), shape=(2 * nfeat, len(ids)))
    b = np.concatenate([P, N]).astype(float)
    t0 = time.time()
    res = milp(c=np.zeros(len(ids)), constraints=LinearConstraint(A, b, b), integrality=np.ones(len(ids)),
               bounds=Bounds(0, 1), options={"time_limit": tlim, "presolve": True})
    dt = time.time() - t0
    if res.x is not None and res.status in (0, 1): return "sat", dt
    if res.status == 2: return "infeasible", dt
    return "unknown", dt

def upward(P, N, X, Y, e, nfeat, n, rng, restarts, Xs, G):
    """Greedy search: among unused examples of D - {e} that update now, present the one that adds to the
    most deficient counters (random tie-breaking); on odd restarts, when none helps, present a random
    updating example. Margins y_i <w, x_i> are kept up to date with the Gram matrix G = X X^T."""
    others = np.array([i for i in range(n) if i != e]); Yv = np.array(Y, dtype=np.int64)
    pos = np.asarray(Xs[Yv > 0].sum(axis=0)).ravel(); neg = np.asarray(Xs[Yv < 0].sum(axis=0)).ravel()
    if Y[e] > 0: pos[list(X[e])] -= 1
    else: neg[list(X[e])] -= 1
    if np.any(pos < P) or np.any(neg < N): return "UP-U0", None, 0
    isPos = Yv > 0
    for r in range(restarts):
        m = np.zeros(n, dtype=np.int64)                 # y_i <w, x_i>
        Pc = np.zeros(nfeat, dtype=np.int64); Nc = np.zeros(nfeat, dtype=np.int64)
        avail = np.ones(n, dtype=bool); avail[e] = False
        noise = np.array([rng.random() for _ in range(n)]) * 0.5
        seq = []
        while True:
            defP = (Pc < P).astype(np.int64); defN = (Nc < N).astype(np.int64)
            if not defP.any() and not defN.any(): break
            score = np.where(isPos, Xs @ defP, Xs @ defN).astype(float)
            elig = avail & (m < 1)
            if not elig.any(): break
            sc = np.where(elig, score + noise, -1.0)
            j = int(np.argmax(sc))
            if score[j] <= 0:
                if r % 2 == 0: break
                cand = np.flatnonzero(elig); j = int(cand[rng.randrange(len(cand))])
            avail[j] = False; seq.append(j)
            f = list(X[j])
            if Y[j] > 0: Pc[f] += 1
            else: Nc[f] += 1
            m += Yv * Y[j] * G[:, j]
        if np.all(Pc >= P) and np.all(Nc >= N):
            sset = set(seq); full = seq + [int(i) for i in others if int(i) not in sset]
            P2, N2, upd = counters(full, X, Y, nfeat)
            assert all(upd[:len(seq)]) and np.all(P2 >= P) and np.all(N2 >= N) and e not in full and len(full) == n - 1
            ok, steps = port_continuation(P, N, P2, N2)
            return "UP-D", dict(extra_mass=int((P2 - P).sum() + (N2 - N).sum()), witness_updates=int(sum(upd)),
                                port="PORT-D" if ok else "PORT-Q", port_lessons=steps), r + 1
    return "UP-Q", None, restarts

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--run", required=True); ap.add_argument("--data", default="")
    ap.add_argument("--restarts", type=int, default=200); ap.add_argument("--tlim", type=float, default=20)
    ap.add_argument("--max", type=int, default=100)
    a = ap.parse_args()
    L = [json.loads(l) for l in open(a.run)]; h = L[0]["header"]
    fmt = h.get("format", "sms")
    if fmt == "synthetic":
        rows = F.load(h["md5"], h["dedupe"], fmt)
    else:
        import hashlib
        md5 = ",".join(hashlib.md5(open(p, "rb").read()).hexdigest() for p in a.data.split(","))
        assert md5 == h["md5"], "data files differ from the run's"
        rows = F.load(a.data, h["dedupe"], fmt)
        if h.get("subsample"): rows = random.Random(1000 + h["seed"]).sample(rows, h["subsample"])
    X, Y, vocab = F.featurise(rows, h["min_df"], h.get("max_features", 0)); n = len(X); nfeat = len(vocab)
    rng = random.Random(h["seed"]); order = list(range(n)); rng.shuffle(order)
    P, N, upd = counters(order, X, Y, nfeat)
    writers = [i for i, u in zip(order, upd) if u]
    assert len(writers) == h["updates"], "run not reproduced"
    rng2 = random.Random(7 + h["seed"])
    rr, cc = zip(*[(i, f) for i in range(n) for f in X[i]]) if any(X) else ((), ())
    Xs = csr_matrix((np.ones(len(rr), dtype=np.int64), (rr, cc)), shape=(n, nfeat))
    G = (Xs @ Xs.T).toarray().astype(np.int32)
    for r in L[1:a.max + 1]:
        e = r["example"]; assert e in set(writers)
        rec = dict(example=e, verdict_w=r["verdict"], n=n, k=nfeat)
        if X[e]:
            st, dt = exact_pn(P, N, X, Y, e, nfeat, a.tlim); rec["exact_pn"] = st; rec["exact_pn_s"] = round(dt, 3)
        else:
            rec["exact_pn"] = "featureless"
        t0 = time.time(); v, info, tries = upward(P, N, X, Y, e, nfeat, n, rng2, a.restarts, Xs, G)
        rec.update(upward=v, tries=tries, up_s=round(time.time() - t0, 2))
        if info: rec.update(info)
        rec["honest_mass"] = int(P.sum() + N.sum())
        print(json.dumps(rec)); sys.stdout.flush()

if __name__ == "__main__":
    main()
