#!/usr/bin/env python3
"""Instance generation + minimal PC / NS degree search.

usage: driver.py PRED FIELD DELTA N SEED_FROM COUNT MAXCOLS [DMAX] [NS_EXTRA]
  PRED  in {xorand, maj5}
  FIELD prime p (2, 3, 65521 ...)
Appends JSON lines to results.jsonl.
"""
import sys, random, json, itertools, subprocess, time, os
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))

def xorand(z):  # Goldreich P5 = z0+z1+z2+z3*z4 (HardHalf.lean xorAnd), positions in tuple order
    return (z[0] ^ z[1] ^ z[2] ^ (z[3] & z[4]))

def maj5(z):    # control: 3-out-of-5 threshold (majority), balanced, non-parity
    return 1 if sum(z) >= 3 else 0

PREDS = {"xorand": xorand, "maj5": maj5}

def gen(n, m, seed):
    rng = random.Random(seed)
    S = [rng.sample(range(n), 5) for _ in range(m)]
    y = [rng.randrange(2) for _ in range(m)]
    return S, y

def satisfiable(n, S, y, Q):
    table = np.array([Q([(a >> k) & 1 for k in range(5)]) for a in range(32)], dtype=np.uint8)
    if n <= 24:
        x = np.arange(1 << n, dtype=np.uint32)
        alive = np.ones(1 << n, dtype=bool)
        for Sj, yj in zip(S, y):
            idx = np.zeros(1 << n, dtype=np.uint8)
            for k, v in enumerate(Sj):
                idx |= (((x >> v) & 1).astype(np.uint8) << k)
            alive &= (table[idx] == yj)
            if not alive.any():
                return False
        return True
    from pysat.solvers import Cadical153
    s = Cadical153()
    for Sj, yj in zip(S, y):
        for a in range(32):
            if table[a] != yj:  # forbid this local assignment
                s.add_clause([-(v + 1) if (a >> k) & 1 else (v + 1) for k, v in enumerate(Sj)])
    r = s.solve(); s.delete(); return r

def axioms(S, y, Q, p):
    """multilinear indicator of violation [Q(x_S) != y] over GF(p) (Mobius transform)."""
    polys = []
    for Sj, yj in zip(S, y):
        viol = [1 if Q([(a >> k) & 1 for k in range(5)]) != yj else 0 for a in range(32)]
        coef = viol[:]  # Mobius: coef[T] = sum_{U<=T} (-1)^{|T-U|} viol[U]
        for k in range(5):
            for a in range(32):
                if a >> k & 1:
                    coef[a] -= coef[a ^ (1 << k)]
        terms = []
        for a in range(32):
            c = coef[a] % p
            if c:
                mask = 0
                for k in range(5):
                    if a >> k & 1:
                        mask |= 1 << Sj[k]
                terms.append((c, mask))
        polys.append(terms)
    return polys

def run_pc(p, n, d, polys, maxcols, mode="pc", chunk=0):
    lines = [f"{p} {n} {d} {maxcols} {chunk}", str(len(polys))]
    for t in polys:
        lines.append(str(len(t)) + " " + " ".join(f"{c} {m}" for c, m in t))
    args = [os.path.join(HERE, "pc")] + (["ns"] if mode == "ns" else [])
    out = subprocess.run(args, input="\n".join(lines) + "\n", capture_output=True, text=True).stdout.strip()
    if out.startswith("skip") or not out:
        return None
    return dict(kv.split("=") for kv in out.split())

def main():
    pred, p, delta, n, s0, cnt, maxcols = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6]), int(sys.argv[7])
    dmax = int(sys.argv[8]) if len(sys.argv) > 8 else 12
    ns_extra = int(sys.argv[9]) if len(sys.argv) > 9 else 2
    chunk = 0 if p == 2 else max(2048, maxcols // 2)
    Q = PREDS[pred]; m = int(round(delta * n))
    seed = s0 * 1000003 + n * 101 + int(delta * 10); done = 0; tried = 0
    while done < cnt:
        seed += 1; tried += 1
        S, y = gen(n, m, seed)
        if satisfiable(n, S, y, Q):
            continue
        polys = axioms(S, y, Q, p)
        d0 = max(max(bin(mk).count("1") for c, mk in t) for t in polys)
        rec = dict(pred=pred, p=p, delta=delta, n=n, m=m, seed=seed, axdeg=d0, pc=None, ns=None, runs=[])
        d = 1; pc_found = None
        while d <= dmax:
            mode = "pc" if pc_found is None else "ns"
            r = run_pc(p, n, d, polys, maxcols, mode, chunk)
            if r is None:
                break
            r["d"] = d; r["mode"] = mode; rec["runs"].append(r)
            if pc_found is None and r["pc"] == "1":
                pc_found = d; rec["pc"] = d
            if r["ns"] == "1":
                rec["ns"] = d; break
            if pc_found is not None and d >= pc_found + ns_extra:
                break
            d += 1
        rec["pc_lb"] = None if pc_found is not None else d - 1  # PC > pc_lb if not found
        rec["ns_lb"] = None if rec["ns"] is not None else (rec["runs"][-1]["d"] if rec["runs"] else 0)
        with open(os.path.join(HERE, "results.jsonl"), "a") as f:
            f.write(json.dumps(rec) + "\n")
        print(pred, p, delta, n, seed, "PC", rec["pc"], "NS", rec["ns"], "pc_lb", rec["pc_lb"], "ns_lb", rec["ns_lb"],
              "maxN", max([int(x["N"]) for x in rec["runs"]] or [0]), "secs", round(sum(float(x["secs"]) for x in rec["runs"]), 1), flush=True)
        done += 1

if __name__ == "__main__":
    main()
