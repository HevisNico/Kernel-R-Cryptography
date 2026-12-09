"""Cross-check of the integer-programming verdicts of forgery_sms.py with an exact SAT solver.

For a verdict U1 (the count condition sum_S y x = V, S without e, is infeasible according to HiGHS),
encode the same 0/1 system in CNF (one totalizer per feature, exact count) and run CaDiCaL.
The verdict is confirmed when CaDiCaL answers UNSATISFIABLE. For D1/D2 verdicts the found subset was
already checked exactly in integers by forgery_sms.py.
Usage: crosscheck_sat.py --data FILE --run runs/vocab_K.jsonl --cadical PATH [--max 5] [--tlim 600]
"""
import argparse, json, subprocess, sys, tempfile, time
import numpy as np
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import forgery_sms as F

class CNF:
    def __init__(self): self.nv = 0; self.cl = []
    def var(self): self.nv += 1; return self.nv
    def add(self, c): self.cl.append(c)

def totalizer(cnf, lits, cap):
    """Unary outputs o[0..min(len,cap)-1], o[i] <-> at least i+1 of lits (saturating at cap)."""
    if len(lits) == 1: return [lits[0]]
    mid = len(lits) // 2
    A = totalizer(cnf, lits[:mid], cap); B = totalizer(cnf, lits[mid:], cap)
    m = min(len(A) + len(B), cap)
    O = [cnf.var() for _ in range(m)]
    for a in range(len(A) + 1):
        for b in range(len(B) + 1):
            s = a + b
            if 1 <= s <= m:                       # A>=a and B>=b -> O>=s
                c = [O[s-1]]
                if a: c.append(-A[a-1])
                if b: c.append(-B[b-1])
                cnf.add(c)
            if s + 1 <= m:                        # A<=a and B<=b -> O<=s
                c = [-O[s]]
                if a < len(A): c.append(A[a])
                if b < len(B): c.append(B[b])
                cnf.add(c)
    return O

def exactly(cnf, lits, K):
    m = len(lits)
    if K < 0 or K > m: cnf.add([]); return
    if K > m - K: lits = [-l for l in lits]; K = m - K
    if K == 0:
        for l in lits: cnf.add([-l])
        return
    O = totalizer(cnf, lits, K + 1)
    cnf.add([O[K-1]])
    if len(O) > K: cnf.add([-O[K]])

def encode(V, X, Y, excl, nfeat):
    cnf = CNF(); var = {}
    for i in range(len(X)):
        if i != excl and X[i]: var[i] = cnf.var()
    byf = [[] for _ in range(nfeat)]
    for i, v in var.items():
        for f in X[i]: byf[f].append(i)
    for f in range(nfeat):
        P = [var[i] for i in byf[f] if Y[i] > 0]; N = [var[i] for i in byf[f] if Y[i] < 0]
        # sum_P s - sum_N s = V_f  <=>  #true(P) + #false(N) = V_f + |N|
        lits = P + [-v for v in N]
        if not lits:
            if V[f] != 0: cnf.add([])
            continue
        exactly(cnf, lits, int(V[f]) + len(N))
    return cnf

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--data", required=True); ap.add_argument("--run", required=True)
    ap.add_argument("--cadical", required=True); ap.add_argument("--max", type=int, default=5)
    ap.add_argument("--tlim", type=int, default=600); ap.add_argument("--verdict", default="U1")
    a = ap.parse_args()
    L = [json.loads(l) for l in open(a.run)]; h = L[0]["header"]
    rows = F.load(a.data, h["dedupe"], h.get("format", "sms"))
    if h.get("subsample"):
        rows = F.random.Random(1000 + h["seed"]).sample(rows, h["subsample"])
    X, Y, vocab = F.featurise(rows, h["min_df"], h.get("max_features", 0)); n = len(X); nfeat = len(vocab)
    rng = F.random.Random(h["seed"]); order = list(range(n)); rng.shuffle(order)
    V, writers = F.train(X, Y, order, nfeat)
    done = 0
    for r in L[1:]:
        if r.get("verdict") != a.verdict: continue
        cnf = encode(V, X, Y, r["example"], nfeat)
        with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as fh:
            fh.write(f"p cnf {cnf.nv} {len(cnf.cl)}\n")
            for c in cnf.cl: fh.write(" ".join(map(str, c)) + " 0\n")
            path = fh.name
        t0 = time.time()
        p = subprocess.run([a.cadical, "-q", "-t", str(a.tlim), path], capture_output=True, text=True)
        status = "UNSAT" if p.returncode == 20 else "SAT" if p.returncode == 10 else "UNKNOWN"
        print(json.dumps(dict(example=r["example"], milp=r["verdict"], sat=status, vars=cnf.nv,
                              clauses=len(cnf.cl), seconds=round(time.time() - t0, 2))))
        sys.stdout.flush()
        done += 1
        if done >= a.max: break

if __name__ == "__main__":
    main()
