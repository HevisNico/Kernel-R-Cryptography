"""Summary of runs_upward/: exact forgery of the signed weights (verdict_w, from runs_law/ and
runs_robust/), exact forgery of the differential counters (exact_pn), upward forgery with direct writes
(upward) and through the learning port only (port)."""
import glob, json, os, re
from collections import Counter, defaultdict
here = os.path.dirname(os.path.abspath(__file__))
def cls(v):
    return {"T0": "deniable", "T1": "deniable", "D1": "deniable", "D2": "deniable", "U0": "undeniable",
            "U1": "undeniable", "QT": "undecided", "QO": "undecided"}[v]
rows = []
for f in sorted(glob.glob(os.path.join(here, "runs_upward", "*", "*.jsonl"))):
    b = os.path.basename(f); part = os.path.basename(os.path.dirname(f))
    if part == "law":
        m = re.match(r"syn_n(\d+)_s(\d+)_k(\d+)_d(\d+)", b); grp = f"synthetic n={m.group(1)}"
    else:
        grp = b.split("_")[0]
    for l in open(f):
        if l.strip(): r = json.loads(l); r["grp"] = grp; rows.append(r)
def table(key):
    g = defaultdict(list)
    for r in rows: g[key(r)].append(r)
    print("| group | writers | signed weights: deniable / undeniable / undecided | counters exact: feasible / infeasible / undecided | upward, direct writes: found / impossible (count) / not found | of those found, through the port only: found / not found |")
    print("|---|---|---|---|---|---|")
    for k in sorted(g):
        R = g[k]; c = Counter(cls(r["verdict_w"]) for r in R); p = Counter(r.get("exact_pn") for r in R)
        u = Counter(r["upward"] for r in R); q = Counter(r.get("port") for r in R if r["upward"] == "UP-D")
        print(f"| {k} | {len(R)} | {c['deniable']} / {c['undeniable']} / {c['undecided']} | {p['sat']} / {p['infeasible']} / {p['unknown']} | "
              f"{u['UP-D']} / {u['UP-U0']} / {u['UP-Q']} | {q['PORT-D']} / {q['PORT-Q']} |")
table(lambda r: r["grp"]); print(); table(lambda r: "all")
print()
print("Cross-table, signed-weight class x counters exact x upward (direct writes):")
ct = Counter((cls(r["verdict_w"]), r.get("exact_pn"), r["upward"]) for r in rows)
for k, v in sorted(ct.items()): print(f"- {k}: {v}")
em = [r["extra_mass"] / r["honest_mass"] for r in rows if r["upward"] == "UP-D"]
if em:
    em.sort(); print(f"\nUpward witnesses found: extra counter mass / honest mass, median {em[len(em)//2]:.2f}, range {em[0]:.2f}-{em[-1]:.2f}.")
