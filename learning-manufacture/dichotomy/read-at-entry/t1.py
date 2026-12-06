"""T1: probes on rest cells with gains on a dose grid. Records fire, latency, reopen, writes."""
import math, json, itertools, numpy as np
from multiprocessing import Pool
from cell import *
Z0 = math.log(0.3)
KS = range(6)   # doses per port; k=5 hits cap ln4
def zof(k): return min(Z_CAP, Z0 + 0.6 * k)
PROBES = [(0,), (1,), (2,), (0, 1), (0, 2), (1, 2), (0, 1, 2)]
def one(args):
    ks, probe = args
    z = [zof(k) for k in ks]
    c = Cell(z)
    t0 = 1.0
    for i in probe: c.deliver(i, t0)
    c.quiesce(extra=1.0)
    rec = dict(ks=ks, probe=probe, fire=len(c.fires) > 0, nf=len(c.fires))
    rec["lat"] = (c.fires[0] - t0) if c.fires else None
    ro = [t for t, k, d in c.log if k == "REOPEN"]
    rec["reopen"] = (ro[0] - t0) if ro else None
    rec["slow_dur"] = (ro[0] - c.fires[0] - 1) if ro else None
    rec["dz"] = list(np.round((c.z - np.array(z)) / 0.6, 6)); rec["db"] = round((c.b - B0) / 0.1, 6)
    rec["minE"] = c.minE
    return rec
if __name__ == "__main__":
    jobs = [(ks, p) for ks in itertools.product(KS, KS, KS) for p in PROBES]
    with Pool(3) as pool: res = pool.map(one, jobs, chunksize=20)
    json.dump(res, open("t1.json", "w"))
    print(len(res), "done")
