#!/usr/bin/env python3
"""Planted (satisfiable) instances: codimension of the degree-d PC closure V_d inside P_{<=d}.
codim 1 + all n linear facts in V  <=>  degree-d PC pins down the planted solution completely.
usage: planted.py PRED P DELTA N D COUNT"""
import sys, json, os, random, driver
pred, p, delta, n, d, cnt = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
Q = driver.PREDS[pred]; m = int(round(delta*n))
for t in range(cnt):
    rng = random.Random(9_000_000 + 1000*n + 10*t + int(10*delta))
    S = [rng.sample(range(n), 5) for _ in range(m)]; x = [rng.randrange(2) for _ in range(n)]
    y = [Q([x[v] for v in Sj]) for Sj in S]
    r = driver.run_pc(p, n, d, driver.axioms(S, y, Q, p), 3_000_000, "pc", 0 if p == 2 else 8192)
    rec = dict(pred=pred, p=p, delta=delta, n=n, d=d, t=t, codim=int(r["N"]) - int(r["rank"]), **r)
    open(os.path.join(driver.HERE, "planted.jsonl"), "a").write(json.dumps(rec) + "\n")
    print(pred, p, delta, n, "d", d, "codim", rec["codim"], "linear_facts", r["pivdeg"].split(",")[1], "N", r["N"], "rounds", r["rounds"], "secs", r["secs"], flush=True)
