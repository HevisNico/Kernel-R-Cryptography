"""C3: exact deniability of training examples for hinge-loss SGD on real text data.

Datasets (--format): SMS Spam Collection (sms), YouTube Spam Collection (youtube), Sentiment
Labelled Sentences (sentiment).

SMS Spam Collection v.1 (Almeida, Gómez Hidalgo, Yamakami, 2011), 5,574 messages, 747 spam,
tab-separated "label<TAB>text", md5 1949b64a224790d01335c2bf8a0e48b2. The md5 of every input file is
recorded in the header of each run.

Model (lean/HingeSGD.lean, with labels): linear model, binary bag-of-words features, no bias, no
regularisation, hinge loss max(0, 1 - y<w, x>), batch size 1, learning rate 1, one epoch in a random
order (seeded). Labels: spam = +1, ham = -1. With learning rate 1 every weight is an integer, and the
final weights are V = sum over the updating examples (the writers) of y x.

Question, for an updating example e: could the same weights V have been produced without e?
  Necessary (count) condition: some subset S of the dataset without e has sum_S y x = V.
  Sufficient certificate (Thudi et al.'s feasibility, any sequence of examples): an order of S in
  which every example of S updates when presented; reproduced by exact simulation.
  Stronger certificate (one epoch over the whole dataset without e): present S in that order, then
  every other example, none of which may update.
Verdicts:
  T0  trivially deniable: e has no feature (it updates but changes nothing); one-epoch certificate;
  T1  trivially deniable: another example j with the same features and label, unused by the honest run,
      takes e's place; one-epoch certificate (verified by exact simulation);
  U0  undeniable by a counting bound: some feature f needs |V_f| examples of sign(V_f) containing f,
      and the dataset without e has fewer (exact, no solver);
  U1  undeniable: the integer program sum_S y x = V, S without e, is infeasible (HiGHS via scipy);
  D1  deniable, any-sequence certificate verified by exact simulation;
  D2  deniable, one-epoch certificate verified by exact simulation;
  QO  the count condition has a solution but no order was found;
  QT  the integer program hit its time limit (undecided).
Stage 1 decides the count condition (pure feasibility; its time is reported as milp_s). Stage 2, if it is
feasible, looks for a solution close to the honest writers (overlap objective, any feasible point) to
build an order. A one-epoch certificate is first tried by splicing: the honest order with e replaced by
the new examples R = S minus the honest writers, each R taken out of its own slot.
"""
import argparse, hashlib, itertools, json, random, re, sys, time
from collections import Counter
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import csr_matrix

def load(path, dedupe, fmt="sms"):
    """Formats: sms (label<TAB>text, spam = +1); youtube (comma-separated files of the YouTube Spam
    Collection, CONTENT and CLASS columns, spam = +1; path may list several files separated by
    commas); sentiment (text<TAB>label, positive = +1; several files separated by commas)."""
    import csv
    rows = []
    if fmt == "sms":
        with open(path, encoding="utf-8", errors="replace") as f:
            for line in f:
                lab, _, txt = line.rstrip("\n").partition("\t")
                rows.append((1 if lab == "spam" else -1, txt))
    elif fmt == "youtube":
        for p in path.split(","):
            with open(p, encoding="utf-8", errors="replace", newline="") as f:
                for r in csv.DictReader(f):
                    rows.append((1 if r["CLASS"].strip() == "1" else -1, r["CONTENT"]))
    elif fmt == "sentiment":
        for p in path.split(","):
            with open(p, encoding="utf-8", errors="replace") as f:
                for line in f:
                    txt, _, lab = line.rstrip("\n").rpartition("\t")
                    if lab.strip() in ("0", "1"):
                        rows.append((1 if lab.strip() == "1" else -1, txt))
    elif fmt == "synthetic":
        # path = "n,k,s,seed": n examples, s active features out of k, labels from a random linear teacher
        n, k, s, sd = (int(v) for v in path.split(","))
        rg = random.Random(sd); wt = [rg.gauss(0, 1) for _ in range(k)]
        for _ in range(n):
            T = rg.sample(range(k), s)
            rows.append((1 if sum(wt[j] for j in T) >= 0 else -1, " ".join(f"f{j}" for j in sorted(T))))
    else:
        raise ValueError(fmt)
    if dedupe:
        seen = set(); out = []
        for y, t in rows:
            if (y, t) in seen: continue
            seen.add((y, t)); out.append((y, t))
        rows = out
    return rows

def featurise(rows, min_df, max_features=0):
    toks = [frozenset(re.findall(r"[a-z0-9]+", t.lower())) for _, t in rows]
    df = Counter(w for s in toks for w in s)
    kept = [w for w, c in df.items() if c >= min_df]
    if max_features:
        kept = sorted(kept, key=lambda w: (-df[w], w))[:max_features]
    vocab = sorted(kept)
    idx = {w: i for i, w in enumerate(vocab)}
    X = [tuple(sorted(idx[w] for w in s if w in idx)) for s in toks]
    Y = [y for y, _ in rows]
    return X, Y, vocab

def train(X, Y, order, nfeat):
    w = np.zeros(nfeat, dtype=np.int64); writers = []
    for i in order:
        if Y[i] * w[list(X[i])].sum() < 1:
            w[list(X[i])] += Y[i]; writers.append(i)
    return w, writers

def simulate(seq, X, Y, nfeat):
    w = np.zeros(nfeat, dtype=np.int64); upd = []
    for i in seq:
        u = Y[i] * w[list(X[i])].sum() < 1
        if u: w[list(X[i])] += Y[i]
        upd.append(u)
    return w, upd

def counting_bound(V, X, Y, excl, nfeat):
    pos = np.zeros(nfeat, dtype=np.int64); neg = np.zeros(nfeat, dtype=np.int64)
    for i, (x, y) in enumerate(zip(X, Y)):
        if i == excl: continue
        if y > 0: pos[list(x)] += 1
        else: neg[list(x)] += 1
    return bool(np.any((V > 0) & (pos < V)) or np.any((V < 0) & (neg < -V)))

def solve_subset(V, X, Y, excl, nfeat, tlim, writers, overlap=False):
    ids = [i for i in range(len(X)) if i != excl and X[i]]
    rows, cols, vals = [], [], []
    for j, i in enumerate(ids):
        for f in X[i]:
            rows.append(f); cols.append(j); vals.append(Y[i])
    A = csr_matrix((vals, (rows, cols)), shape=(nfeat, len(ids)))
    t0 = time.time()
    wset = set(writers)
    cost = (np.array([-1.0 if i in wset else 1.0 for i in ids]) if overlap
            else np.zeros(len(ids)))
    res = milp(c=cost, constraints=LinearConstraint(A, V, V),
               integrality=np.ones(len(ids)), bounds=Bounds(0, 1),
               options={"time_limit": tlim, "presolve": True})
    dt = time.time() - t0
    if res.x is not None and res.status in (0, 1):
        S = [ids[j] for j in range(len(ids)) if res.x[j] > 0.5]
        return "sat", S, dt
    if res.status == 2: return "infeasible", None, dt
    return "unknown", None, dt

def all_update(seq, X, Y, nfeat):
    w = np.zeros(nfeat, dtype=np.int64)
    for i in seq:
        if not (Y[i] * w[list(X[i])].sum() < 1): return False
        w[list(X[i])] += Y[i]
    return True

def order_by_insertion(S, writers, X, Y, nfeat):
    """Honest order of the kept writers; insert each new example at the first position that keeps
    every example of the sequence updating."""
    Sset = set(S); seq = [i for i in writers if i in Sset]
    extras = [i for i in S if i not in set(writers)]
    if not all_update(seq, X, Y, nfeat):
        return None if extras else None
    for i in extras:
        for pos in range(len(seq) + 1):
            cand = seq[:pos] + [i] + seq[pos:]
            if all_update(cand, X, Y, nfeat): seq = cand; break
        else:
            return None
    return seq

def order_greedy(S, priority, X, Y, nfeat, V):
    """Take, again and again, the first remaining example (in priority order) that updates now;
    examples left over are then inserted wherever the whole sequence keeps updating."""
    rem = sorted(S, key=priority); w = np.zeros(nfeat, dtype=np.int64); seq = []
    while rem:
        for k, i in enumerate(rem):
            if Y[i] * w[list(X[i])].sum() < 1:
                w[list(X[i])] += Y[i]; seq.append(i); rem.pop(k); break
        else:
            break
    stuck = len(rem)
    for i in rem:
        for pos in range(len(seq) + 1):
            cand = seq[:pos] + [i] + seq[pos:]
            if all_update(cand, X, Y, nfeat): seq = cand; break
        else:
            return None, stuck
    w2, upd = simulate(seq, X, Y, nfeat)
    return (seq if (all(upd) and np.array_equal(w2, V)) else None), stuck

def splice(S, e, writers, order, X, Y, nfeat, V, n):
    """One-epoch certificate: keep the honest order, put R = S minus the honest writers at e's slot."""
    Sset = set(S); W = set(writers)
    if not (W - {e}) <= Sset: return False
    R = [i for i in S if i not in W]
    if len(R) > 5: return False
    k = order.index(e)
    for perm in itertools.permutations(R):
        Rs = set(perm)
        seq = [i for i in order[:k] if i not in Rs] + list(perm) + [i for i in order[k+1:] if i not in Rs]
        w2, _ = simulate(seq, X, Y, nfeat)
        if len(seq) == n - 1 and np.array_equal(w2, V): return True
    return False

def order_any_sequence(S, X, Y, nfeat, V, rng, restarts):
    for _ in range(restarts):
        rem = list(S); rng.shuffle(rem); w = np.zeros(nfeat, dtype=np.int64); seq = []
        while rem:
            for k, i in enumerate(rem):
                if Y[i] * w[list(X[i])].sum() < 1:
                    w[list(X[i])] += Y[i]; seq.append(i); rem.pop(k); break
            else:
                break
        if not rem and np.array_equal(w, V): return seq
    return None

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--data", required=True); ap.add_argument("--min_df", type=int, default=1)
    ap.add_argument("--max_features", type=int, default=0)
    ap.add_argument("--subsample", type=int, default=0)
    ap.add_argument("--format", default="sms", choices=["sms", "youtube", "sentiment", "synthetic"])
    ap.add_argument("--dedupe", type=int, default=1); ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--sample", type=int, default=100); ap.add_argument("--tlim", type=float, default=120)
    ap.add_argument("--tlim2", type=float, default=30)
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    md5 = (a.data if a.format == "synthetic" else
           ",".join(hashlib.md5(open(p, "rb").read()).hexdigest() for p in a.data.split(",")))
    rows = load(a.data, a.dedupe, a.format)
    if a.subsample:
        rows = random.Random(1000 + a.seed).sample(rows, a.subsample)
    X, Y, vocab = featurise(rows, a.min_df, a.max_features); n = len(X); nfeat = len(vocab)
    rng = random.Random(a.seed); order = list(range(n)); rng.shuffle(order)
    V, writers = train(X, Y, order, nfeat)
    acc = np.mean([1 if (V[list(x)].sum() >= 0) == (y > 0) else 0 for x, y in zip(X, Y)])
    wtest, _ = simulate(order, X, Y, nfeat); assert np.array_equal(wtest, V)
    cand = sorted(set(writers)); rng.shuffle(cand); cand = cand[:a.sample]
    head = dict(format=a.format, md5=md5, messages=n, spam=sum(1 for y in Y if y > 0), features=nfeat, min_df=a.min_df,
                max_features=a.max_features, subsample=a.subsample, featureless=sum(1 for x in X if not x),
                dedupe=a.dedupe, seed=a.seed, updates=len(writers), train_acc=float(acc))
    print(json.dumps(head)); sys.stdout.flush()
    with open(a.out, "w") as fo:
        fo.write(json.dumps({"header": head}) + "\n")
        for e in cand:
            rec = dict(example=e, label=Y[e], nfeat_example=len(X[e]))
            wset = set(writers)
            twin = next((j for j in range(n) if j != e and j not in wset and X[j] == X[e] and Y[j] == Y[e]), None)
            if not X[e] or twin is not None:
                seq = [i for i in order if i != e and i != twin]
                if twin is not None:
                    k = order.index(e); seq = [i for i in order[:k] if i != twin] + [twin] + [i for i in order[k+1:] if i != twin]
                w2, _ = simulate(seq, X, Y, nfeat)
                assert np.array_equal(w2, V) and len(seq) == n - 1
                rec["verdict"] = "T0" if not X[e] else "T1"
            elif counting_bound(V, X, Y, e, nfeat):
                rec["verdict"] = "U0"
            else:
                st, S, dt = solve_subset(V, X, Y, e, nfeat, a.tlim, writers); rec["milp"] = st; rec["milp_s"] = round(dt, 3)
                if st == "sat":
                    st2, S2, dt2 = solve_subset(V, X, Y, e, nfeat, a.tlim2, writers, overlap=True)
                    rec["milp2_s"] = round(dt2, 3)
                    if st2 == "sat": S = S2
                if st == "infeasible": rec["verdict"] = "U1"
                elif st == "unknown": rec["verdict"] = "QT"
                elif splice(S, e, writers, order, X, Y, nfeat, V, n):
                    rec["verdict"] = "D2"; rec["S_size"] = len(S); rec["S_minus_writers"] = len(set(S) - set(writers))
                else:
                    Sw = np.zeros(nfeat, dtype=np.int64)
                    for i in S: Sw[list(X[i])] += Y[i]
                    assert np.array_equal(Sw, V) and e not in S
                    rec["S_size"] = len(S); rec["S_minus_writers"] = len(set(S) - set(writers))
                    pos = {i: k for k, i in enumerate(order)}
                    seq = order_by_insertion(S, writers, X, Y, nfeat)
                    if seq is None:
                        seq, stuck = order_greedy(S, lambda i: pos[i], X, Y, nfeat, V)
                        rec["greedy_stuck"] = stuck
                    if seq is None: seq = order_any_sequence(S, X, Y, nfeat, V, rng, 20)
                    if seq is None: rec["verdict"] = "QO"
                    else:
                        rest = [i for i in range(n) if i != e and i not in set(S)]
                        w2, upd = simulate(seq + rest, X, Y, nfeat)
                        ok_epoch = np.array_equal(w2, V)
                        rec["verdict"] = "D2" if ok_epoch else "D1"
            fo.write(json.dumps(rec) + "\n"); fo.flush()
            print(json.dumps(rec)); sys.stdout.flush()

if __name__ == "__main__":
    main()
