"""Lattice attack on the count condition (forger's side), for the synthetic runs of runs_law/.

For a writer e, a forgery needs s in {0,1}^N over the other examples with sum_i s_i c_i = t, where
c_i = y_i x_i for an example that did not update (it is added) and c_i = -y_i x_i for a writer
(it is dropped), and t = y_e x_e. This is a multidimensional subset sum. Lagarias–Odlyzko embedding:
rows (e_i, W c_i, 0) and (0, -W t, 1); a solution is a vector (s, 0, 1). The basis is reduced by
latred (LLL, then BKZ-beta), and every reduced row, and every sum or difference of two reduced rows,
is tested. A hit is verified exactly: the subset S = writers - {e} - dropped + added has sum V.
Usage: lattice_attack.py --run RUN.jsonl --latred PATH --betas 0,10,20 [--only QT,D1,...]
"""
import argparse, json, math, os, subprocess, sys, time
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import forgery_sms as F

def reduce(rows, beta, latred, tlim):
    n = len(rows); m = len(rows[0])
    inp = f"{n} {m}\n" + "\n".join(" ".join(map(str, r)) for r in rows) + "\n"
    try:
        p = subprocess.run([latred, str(beta)], input=inp, capture_output=True, text=True, timeout=tlim)
    except subprocess.TimeoutExpired:
        return None
    if p.returncode: return None
    L = p.stdout.split("\n"); n2, _ = map(int, L[0].split())
    return np.array([list(map(int, L[1 + i].split())) for i in range(n2)], dtype=np.int64)

def find(R, N, k):
    """rows v with v[N:N+k] == 0 and v[-1] = +-1 and v[:N] in {0,1} after sign; also pairs."""
    sig = R[:, -1]; mid = R[:, N:N+k]
    def ok(v):
        if v[-1] == 0 or abs(v[-1]) != 1 or np.any(v[N:N+k]): return None
        x = v[:N] * v[-1]
        if np.all((x == 0) | (x == 1)) and x.any(): return x
        return None
    for v in R:
        x = ok(v)
        if x is not None: return x
    nr = len(R)
    for i in range(nr):
        for j in range(i + 1, nr):
            for v in (R[i] + R[j], R[i] - R[j]):
                x = ok(v)
                if x is not None: return x
    return None

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--run", required=True); ap.add_argument("--latred", required=True)
    ap.add_argument("--betas", default="0,10,20"); ap.add_argument("--only", default="")
    ap.add_argument("--tlim", type=float, default=600); ap.add_argument("--max", type=int, default=100)
    a = ap.parse_args()
    L = [json.loads(l) for l in open(a.run)]; h = L[0]["header"]
    rows = F.load(h["md5"] if h.get("format") == "synthetic" else None, h["dedupe"], h.get("format", "sms"))
    X, Y, vocab = F.featurise(rows, h["min_df"], h.get("max_features", 0)); n = len(X); nfeat = len(vocab)
    rng = F.random.Random(h["seed"]); order = list(range(n)); rng.shuffle(order)
    V, writers = F.train(X, Y, order, nfeat); Wset = set(writers)
    only = set(a.only.split(",")) if a.only else None
    done = 0
    for r in L[1:]:
        if only and r["verdict"] not in only: continue
        e = r["example"]
        ids = [i for i in range(n) if i != e and X[i]]
        N = len(ids); k = nfeat
        C = np.zeros((N, k), dtype=np.int64)
        for j, i in enumerate(ids):
            sgn = -Y[i] if i in Wset else Y[i]
            C[j, list(X[i])] = sgn
        t = np.zeros(k, dtype=np.int64); t[list(X[e])] = Y[e]
        Wt = int(math.ceil(2 * math.sqrt(N)))
        basis = np.zeros((N + 1, N + k + 1), dtype=np.int64)
        basis[:N, :N] = np.eye(N, dtype=np.int64); basis[:N, N:N+k] = Wt * C
        basis[N, N:N+k] = -Wt * t; basis[N, -1] = 1
        rec = dict(example=e, milp_verdict=r["verdict"], dim=N + 1, k=k)
        for beta in [int(b) for b in a.betas.split(",")]:
            t0 = time.time(); R = reduce(basis.tolist(), beta, a.latred, a.tlim); dt = time.time() - t0
            if R is None: rec[f"b{beta}"] = "timeout"; continue
            x = find(R, N, k)
            if x is None: rec[f"b{beta}"] = f"none ({dt:.1f}s)"; continue
            add = [ids[j] for j in range(N) if x[j] and ids[j] not in Wset]
            drop = [ids[j] for j in range(N) if x[j] and ids[j] in Wset]
            S = (Wset - {e} - set(drop)) | set(add)
            Sw = np.zeros(nfeat, dtype=np.int64)
            for i in S: Sw[list(X[i])] += Y[i]
            assert np.array_equal(Sw, V), "lattice solution does not verify"
            rec[f"b{beta}"] = f"FORGERY size {len(add) + len(drop)} ({dt:.1f}s)"
            break
        print(json.dumps(rec)); sys.stdout.flush()
        done += 1
        if done >= a.max: break

if __name__ == "__main__":
    main()
