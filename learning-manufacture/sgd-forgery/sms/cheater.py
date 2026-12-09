"""Stronger cheater against irreversible counters (follows upward.py).

For every writer e of a run (hinge SGD, learning rate 1, binary features, one epoch), with honest counters
(P, N) read from an irreversible body:
  EX    exact forgery of the counters: an e-free sequence, every example updating, whose counters equal
        (P, N). Then the body already reads as reached without e; no cheat is needed. Searched from the
        integer-program solution, ordered by randomised greedy restarts; verified by exact simulation.
  UP    upward witnesses (second door): e-free sequences whose counters dominate (P, N). Seeds: the honest
        order without e (one epoch); randomised greedy restarts as in upward.py. Each restart gives two
        targets: the any-sequence prefix (only the updating examples presented) and the full epoch.
  PORT  single door: from the honest body, lessons of the cheater's choice through the learning rule,
        to reach one of the targets exactly. Randomised greedy, several attempts per target, up to
        --targets targets. Every lesson is a genuine update; the final counters are compared exactly.
Usage: cheater.py --run RUN.jsonl [--data PATHS] [--restarts 100] [--targets 40] [--attempts 5]
"""
import argparse, json, os, random, sys, time
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import csr_matrix
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import forgery_sms as F
from upward import counters

def exact_pn_solution(P, N, X, Y, e, nfeat, tlim):
    ids = [i for i in range(len(X)) if i != e and X[i]]
    rows, cols = [], []
    for j, i in enumerate(ids):
        for f in X[i]: rows.append(f + (0 if Y[i] > 0 else nfeat)); cols.append(j)
    A = csr_matrix((np.ones(len(rows)), (rows, cols)), shape=(2 * nfeat, len(ids)))
    b = np.concatenate([P, N]).astype(float)
    res = milp(c=np.zeros(len(ids)), constraints=LinearConstraint(A, b, b), integrality=np.ones(len(ids)),
               bounds=Bounds(0, 1), options={"time_limit": tlim, "presolve": True})
    if res.x is not None and res.status in (0, 1):
        return "sat", [ids[j] for j in range(len(ids)) if res.x[j] > 0.5]
    return ("infeasible" if res.status == 2 else "unknown"), None

def order_all_update(S, Y, G, rng, restarts):
    """Randomised greedy: present, again and again, a random remaining member of S that updates now."""
    Yv = np.array(Y, dtype=np.int64); S = list(S)
    for _ in range(restarts):
        m = np.zeros(len(Y), dtype=np.int64); rem = set(S); seq = []
        while rem:
            el = [i for i in rem if m[i] < 1]
            if not el: break
            i = rng.choice(el); rem.discard(i); seq.append(i); m += Yv * Y[i] * G[:, i]
        if not rem: return seq
    return None

def greedy_witness(P, N, X, Y, e, n, nfeat, rng, Xs, G, r):
    Yv = np.array(Y, dtype=np.int64); isPos = Yv > 0
    m = np.zeros(n, dtype=np.int64); Pc = np.zeros(nfeat, dtype=np.int64); Nc = np.zeros(nfeat, dtype=np.int64)
    avail = np.ones(n, dtype=bool); avail[e] = False
    noise = np.array([rng.random() for _ in range(n)]) * 0.5; seq = []
    while True:
        defP = (Pc < P).astype(np.int64); defN = (Nc < N).astype(np.int64)
        if not defP.any() and not defN.any(): break
        score = np.where(isPos, Xs @ defP, Xs @ defN).astype(float)
        elig = avail & (m < 1)
        if not elig.any(): break
        j = int(np.argmax(np.where(elig, score + noise, -1.0)))
        if score[j] <= 0:
            if r % 2 == 0: break
            cand = np.flatnonzero(elig); j = int(cand[rng.randrange(len(cand))])
        avail[j] = False; seq.append(j); f = list(X[j])
        if Y[j] > 0: Pc[f] += 1
        else: Nc[f] += 1
        m += Yv * Y[j] * G[:, j]
    if np.all(Pc >= P) and np.all(Nc >= N): return seq
    return None

def port_reach(P, N, TP, TN, rng, mode, max_steps=100000):
    Pc, Nc = P.copy(), N.copy(); w = Pc - Nc; steps = 0
    while steps < max_steps:
        dP = np.flatnonzero(Pc < TP); dN = np.flatnonzero(Nc < TN)
        if len(dP) == 0 and len(dN) == 0: return True, steps
        moves = []
        for sgn, D in ((1, dP), (-1, dN)):
            if not len(D): continue
            key = sgn * w[D]
            idx = D[np.argsort(key, kind="stable")] if mode == 0 else D[rng.sample(range(len(D)), len(D))]
            Fs = []; s = 0
            for f in idx:
                if sgn * (s + w[f]) < 1: Fs.append(f); s += w[f]
            if Fs and sgn * s < 1: moves.append((sgn, Fs))
        if not moves: return False, steps
        sgn, Fs = moves[rng.randrange(len(moves))] if mode else moves[0]
        if mode == 2 and len(Fs) > 1: Fs = rng.sample(Fs, rng.randrange(1, len(Fs) + 1))
        w[Fs] += sgn
        if sgn > 0: Pc[Fs] += 1
        else: Nc[Fs] += 1
        steps += 1
    return False, steps

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--run", required=True); ap.add_argument("--data", default="")
    ap.add_argument("--restarts", type=int, default=100); ap.add_argument("--targets", type=int, default=40)
    ap.add_argument("--attempts", type=int, default=5); ap.add_argument("--tlim", type=float, default=20)
    a = ap.parse_args()
    L = [json.loads(l) for l in open(a.run)]; h = L[0]["header"]; fmt = h.get("format", "sms")
    if fmt == "synthetic":
        rows = F.load(h["md5"], h["dedupe"], fmt)
    else:
        import hashlib
        assert ",".join(hashlib.md5(open(p, "rb").read()).hexdigest() for p in a.data.split(",")) == h["md5"]
        rows = F.load(a.data, h["dedupe"], fmt)
        if h.get("subsample"): rows = random.Random(1000 + h["seed"]).sample(rows, h["subsample"])
    X, Y, vocab = F.featurise(rows, h["min_df"], h.get("max_features", 0)); n = len(X); nfeat = len(vocab)
    rng0 = random.Random(h["seed"]); order = list(range(n)); rng0.shuffle(order)
    P, N, upd = counters(order, X, Y, nfeat)
    writers = [i for i, u in zip(order, upd) if u]; assert len(writers) == h["updates"]
    rr, cc = zip(*[(i, f) for i in range(n) for f in X[i]])
    Xs = csr_matrix((np.ones(len(rr), dtype=np.int64), (rr, cc)), shape=(n, nfeat))
    G = (Xs @ Xs.T).toarray().astype(np.int32)
    for r in L[1:]:
        e = r["example"]; rng = random.Random(1000003 * h["seed"] + e); t0 = time.time()
        rec = dict(example=e, verdict_w=r["verdict"], n=n, k=nfeat)
        # EX: exact forgery of the counters
        st, S = exact_pn_solution(P, N, X, Y, e, nfeat, a.tlim); rec["exact_pn"] = st; rec["EX"] = False
        if st == "sat":
            seq = order_all_update(S, Y, G, rng, 50)
            if seq is not None:
                P2, N2, u2 = counters(seq, X, Y, nfeat)
                rec["EX"] = bool(all(u2) and np.array_equal(P2, P) and np.array_equal(N2, N) and e not in seq)
        # UP: witnesses
        others = [i for i in range(n) if i != e]
        targets = []
        P2, N2, _ = counters([i for i in order if i != e], X, Y, nfeat)
        if np.all(P2 >= P) and np.all(N2 >= N): targets.append(("honest-order", P2, N2))
        pos = np.asarray(Xs[np.array(Y) > 0].sum(axis=0)).ravel(); neg = np.asarray(Xs[np.array(Y) < 0].sum(axis=0)).ravel()
        if Y[e] > 0: pos[list(X[e])] -= 1
        else: neg[list(X[e])] -= 1
        up_u0 = bool(np.any(pos < P) or np.any(neg < N))
        if not up_u0:
            for k in range(a.restarts):
                if len(targets) >= a.targets: break
                seq = greedy_witness(P, N, X, Y, e, n, nfeat, rng, Xs, G, k)
                if seq is None: continue
                Pa, Na, ua = counters(seq, X, Y, nfeat); assert all(ua)
                targets.append(("any-sequence", Pa, Na))
                full = seq + [i for i in others if i not in set(seq)]
                Pf, Nf, _ = counters(full, X, Y, nfeat)
                targets.append(("one-epoch", Pf, Nf))
        for _, TP, TN in targets: assert np.all(TP >= P) and np.all(TN >= N)
        rec["UP"] = "U0" if up_u0 else ("D" if targets else "Q"); rec["targets"] = len(targets)
        # PORT: single door
        rec["PORT"] = False
        for kind, TP, TN in targets:
            for att in range(a.attempts):
                ok, steps = port_reach(P, N, TP, TN, rng, att % 3)
                if ok:
                    rec.update(PORT=True, port_target=kind, port_lessons=steps,
                               port_extra=int((TP - P).sum() + (TN - N).sum())); break
            if rec["PORT"]: break
        rec["s"] = round(time.time() - t0, 2)
        print(json.dumps(rec)); sys.stdout.flush()

if __name__ == "__main__":
    main()
