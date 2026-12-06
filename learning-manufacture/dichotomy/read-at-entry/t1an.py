import json, math, collections, itertools, numpy as np
R = json.load(open("t1.json"))
def H(labels):
    c = collections.Counter(labels); n = sum(c.values())
    return -sum(v / n * math.log2(v / n) for v in c.values())
states = sorted({tuple(r["ks"]) for r in R}); Hz = math.log2(len(states))
# distinct effective states (cap collapses nothing: k=5 -> cap distinct from k=4)
print("states", len(states), "H(z)=%.3f bits" % Hz)
by = collections.defaultdict(dict)
for r in R: by[tuple(r["probe"])][tuple(r["ks"])] = r
def q(x, d): return None if x is None else (round(x, 7) if d == 0 else math.floor(x / d))
print("probe | I(fire) | I(fire,lat) d=exact,1e-3,1e-2,0.05 | I(reopen) exact | I(slowdur) exact | max |dz|,|db| written")
for p, d in by.items():
    rows = [d[s] for s in states]
    f = [r["fire"] for r in rows]
    out = [H(f)]
    for dd in (0, 1e-3, 1e-2, 0.05): out.append(H([(r["fire"], q(r["lat"], dd)) for r in rows]))
    ro = H([q(r["reopen"], 0) for r in rows]); sd = H([q(r["slow_dur"], 0) for r in rows])
    mdz = max(max(abs(x) for x in r["dz"]) for r in rows if r["fire"]) if any(f) else None
    mdb = max(abs(r["db"]) for r in rows if r["fire"]) if any(f) else None
    mdzn = max(max(abs(x) for x in r["dz"]) for r in rows if not r["fire"])
    print(p, " ".join("%.3f" % x for x in out), "| %.3f | %.3f | fired: dz %s db %s | nonfired dz %.3f" % (ro, sd, mdz, mdb, mdzn),
          " nfires", set(r["nf"] for r in rows), " slowdur set", sorted({round(r["slow_dur"], 6) for r in rows if r["slow_dur"]})[:3])
# all 7 probes jointly (each on a fresh copy, i.e. without writes)
for dd in (0, 1e-3, 1e-2, 0.05):
    joint = [tuple((by[p][s]["fire"], q(by[p][s]["lat"], dd)) for p in by) for s in states]
    print("joint 7 probes d=%g: %.3f bits of %.3f" % (dd, H(joint), Hz))
# latency vs G table
G = {}
for r in R:
    if r["fire"]:
        g = sum(math.exp(min(math.log(4), math.log(.3) + .6 * r["ks"][i])) for i in r["probe"])
        G[round(g, 6)] = r["lat"]
gs = sorted(G); print("fire threshold G between", max([round(math.exp(min(math.log(4), math.log(.3)+.6*k)),4) for k in range(6)] and [0]) , "; min G fired", gs[0], "lat", G[gs[0]], "; max G", gs[-1], "lat", G[gs[-1]])
for g in gs[::max(1, len(gs)//15)]: print("  G=%.4f lat=%.6f" % (g, G[g]))
mono = all(G[gs[i]] > G[gs[i+1]] for i in range(len(gs)-1)); print("latency strictly decreasing in G:", mono)
print("min latency gap between distinct G:", min(G[gs[i]] - G[gs[i+1]] for i in range(len(gs)-1)))
print("minE", min(r["minE"] for r in R))
