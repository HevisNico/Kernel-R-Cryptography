"""Summarise runs_lattice/: lattice forgeries found, by setting and by the integer-programming verdict."""
import glob, json, os, re
from collections import defaultdict, Counter
here = os.path.dirname(os.path.abspath(__file__))
G = defaultdict(list)
for p in glob.glob(os.path.join(here, "runs_lattice", "lat_*.jsonl")):
    m = re.match(r"lat_n(\d+)_s(\d+)_k(\d+)_d(\d+)\.jsonl", os.path.basename(p))
    for l in open(p):
        G[(int(m.group(1)), int(m.group(2)), int(m.group(3)))].append(json.loads(l))
print("| n | s | k | k/n | writers | integer programming: feasible / infeasible / undecided | lattice forgery found (LLL, BKZ-10, BKZ-20) |")
print("|---|---|---|---|---|---|---|")
FEAS = {"T0", "T1", "D1", "D2", "QO"}; INF = {"U0", "U1"}
for (n, s, k) in sorted(G):
    R = G[(n, s, k)]
    f = sum(r["milp_verdict"] in FEAS for r in R); i = sum(r["milp_verdict"] in INF for r in R); q = sum(r["milp_verdict"] == "QT" for r in R)
    hit = sum(any(str(r.get(b, "")).startswith("FORGERY") for b in ("b0", "b10", "b20")) for r in R)
    to = sum(any(r.get(b) == "timeout" for b in ("b0", "b10", "b20")) for r in R)
    print(f"| {n} | {s} | {k} | {k/n:.2f} | {len(R)} | {f} / {i} / {q} | {hit} of {len(R)}" + (f" ({to} with a timeout)" if to else "") + " |")
