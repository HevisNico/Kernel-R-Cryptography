#!/usr/bin/env python3
"""Large-n test: is PC degree <= d refutation still found? usage: fixed_d.py PRED P DELTA N D COUNT
PC is run first (a refutation certifies unsat); if not refuted, satisfiability is checked by SAT
and satisfiable instances are discarded (so the sample is uniform conditioned on unsat)."""
import sys, json, os, driver
pred, p, delta, n, d, cnt = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
Q = driver.PREDS[pred]; m = int(round(delta*n)); seed = 77_000_000 + n*1000 + int(delta*10)*100000*0 + int(delta*10)
done = 0
while done < cnt:
    seed += 1
    S, y = driver.gen(n, m, seed); pol = driver.axioms(S, y, Q, p)
    r = driver.run_pc(p, n, d, pol, 3_000_000)
    if r is None: print("too big"); break
    if r["pc"] != "1":
        if driver.satisfiable(n, S, y, Q): continue
    rec = dict(pred=pred, p=p, delta=delta, n=n, m=m, seed=seed, d=d, **r)
    open(os.path.join(driver.HERE, "fixed_d.jsonl"), "a").write(json.dumps(rec)+"\n")
    print(pred, p, delta, n, "d", d, "ns", r["ns"], "pc", r["pc"], "N", r["N"], "rank", r["rank"], "secs", r["secs"], flush=True)
    done += 1
