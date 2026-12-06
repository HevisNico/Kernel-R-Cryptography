"""T2: does each read (entry into the present) write a whole b dose? does it write z?"""
import math, json, numpy as np
from cell import *
out = {}
def summary(c, z0):
    return dict(fires=[round(f, 6) for f in c.fires], dz=list(np.round((c.z - np.array(z0)) / 0.6, 6)),
                b=round(c.b, 6), db_doses=round((c.b - B0) / 0.1, 6),
                sections=[dict(port=s["port"], kind=s["kind"], t0=round(s["t0"], 4), dz=round(s["dz"], 6), db=round(s["db"], 6)) for s in c.sections])
# A: repeated isolated reads (probe port1, g=4), each after full quiescence
z0 = [math.log(.3), math.log(4), math.log(.3)]
c = Cell(z0); rows = []
for n in range(20):
    t = c.t + 1.0; c.deliver(1, t); c.quiesce()
    ro = [x for x, k, d in c.log if k == "REOPEN"][-1]
    rows.append(dict(read=n + 1, lat=round(c.fires[-1] - t, 9), b=round(c.b, 9), z1=round(c.z[1], 9), reopen_after=round(ro - t, 6)))
out["A_isolated_reads"] = rows
# B: read + knock: probe port1 fires, then pulse port2 (and port0) at +3 while SLOW -> protected MARK
c = Cell(z0); rows = []
for n in range(16):
    t = c.t + 1.0; c.deliver(1, t); c.deliver(2, t + 3.0); bb = c.b; c.quiesce()
    ro = [x for x, k, d in c.log if k == "REOPEN"][-1]
    rows.append(dict(read=n + 1, lat=round(c.fires[-1] - t, 9), b=round(c.b, 9), db=round((c.b - bb) / .1, 6), z=list(np.round(c.z, 6)),
                     slow=round(ro - c.fires[-1] - 1, 6), capped=c.bcap))
out["B_read_plus_knock"] = rows
# C: read where firing occurs within the trigger pulse's MARK window (partial protected dose):
# prime q with a subthreshold pulse on port0, then pulse port1 at offset d; scan d
rows = []
for d in np.round(np.arange(0.2, 1.3, 0.02), 3):
    z = [math.log(1.5), math.log(4), math.log(.3)]
    c = Cell(z); c.deliver(0, 1.0); c.deliver(1, 1.0 + d); c.quiesce()
    s = summary(c, z); s["d"] = float(d); rows.append(s)
out["C_primed_scan"] = rows
# D: firing without any MARK: second pulse on same port arrives while aux SILENT
rows = []
for gz in [1.2, 1.4, 1.6]:
    z = [math.log(.3), math.log(gz), math.log(.3)]
    c = Cell(z); c.deliver(1, 1.0); c.deliver(1, 2.0); c.quiesce()
    s = summary(c, z); s["g1"] = gz; rows.append(s)
out["D_same_port_repeat"] = rows
# E: failed read (no fire) writes z: single-port probe on weak port, repeated
z = [math.log(.3), math.log(1.2), math.log(.3)]
c = Cell(z); rows = []
for n in range(6):
    t = c.t + 1.0; nf = len(c.fires); c.deliver(0, t); c.quiesce()
    rows.append(dict(probe=n + 1, fired=len(c.fires) > nf, lat=(round(c.fires[-1] - t, 6) if len(c.fires) > nf else None),
                     z0=round(c.z[0], 6), g0=round(math.exp(c.z[0]), 6), b=round(c.b, 6)))
out["E_failed_reads_staircase"] = rows
json.dump(out, open("t2.json", "w"), indent=1, default=float)
for k, v in out.items():
    print("==", k)
    for r in v:
        r2 = {kk: vv for kk, vv in r.items() if kk != "sections"}
        print(r2)
        if "sections" in r and k != "C_primed_scan": print("   ", r["sections"])
