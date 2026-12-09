"""Test of the first-moment law on synthetic data (runs_law/).

For each (n, s, k), over data seeds: share of sampled writers whose count condition is feasible
(a subset of the other examples has the same sum: verdicts T0, T1, D1, D2, QO), infeasible (U0, U1)
or undecided (QT), and the median solver time. The observed edge is where the feasible share crosses
1/2 (linear interpolation in k/n, between two adjacent points where at least half of the writers are
decided); the predicted edge comes from first_moment.py.
"""
import glob, json, os, re, statistics, sys
from collections import defaultdict
import first_moment as FM

FEAS = {"T0", "T1", "D1", "D2", "QO"}; INF = {"U0", "U1"}

def main():
    here = os.path.dirname(os.path.abspath(__file__))
    G = defaultdict(list)
    for p in glob.glob(os.path.join(here, "runs_law", "*.jsonl")):
        m = re.match(r"syn_n(\d+)_s(\d+)_k(\d+)_d(\d+)\.jsonl", os.path.basename(p))
        L = [json.loads(l) for l in open(p)]
        if len(L) < 2: continue
        G[(int(m.group(1)), int(m.group(2)))].append((int(m.group(3)), L[0]["header"], L[1:]))
    out = ["| n | s | k | k/n | k/u | writers | feasible | infeasible | undecided | median solver s |",
           "|---|---|---|---|---|---|---|---|---|---|"]
    edges = []
    for (n, s) in sorted(G):
        byk = defaultdict(list)
        for k, h, R in G[(n, s)]: byk[k].append((h, R))
        pts = []
        for k in sorted(byk):
            R = [r for _, RR in byk[k] for r in RR]
            u = statistics.mean(h["updates"] for h, _ in byk[k])
            f = sum(r["verdict"] in FEAS for r in R); i = sum(r["verdict"] in INF for r in R)
            q = sum(r["verdict"] == "QT" for r in R)
            ts = [r["milp_s"] for r in R if "milp_s" in r]
            med = f"{statistics.median(ts):.2f}" if ts else "–"
            out.append(f"| {n} | {s} | {k} | {k/n:.2f} | {k/u:.2f} | {len(R)} | {f} | {i} | {q} | {med} |")
            if f + i >= len(R) / 2: pts.append((k / n, f / (f + i)))
            else: pts.append((k / n, None))
        obs = None
        for (x0, y0), (x1, y1) in zip(pts, pts[1:]):
            if y0 is None or y1 is None: continue
            if y0 >= 0.5 > y1:
                obs = x0 + (y0 - 0.5) * (x1 - x0) / (y0 - y1); break
        pred = FM.edge(n, s)
        lo = max((x for x, y in pts if y is not None and y >= 0.5), default=None)
        hi = min((x for x, y in pts if y is not None and y < 0.5 and (lo is None or x > lo)), default=None)
        edges.append((n, s, obs, pred / n if pred else None, lo, hi))
    print("\n".join(out)); print()
    print("| n | s | bracket: last k/n mostly feasible – first k/n mostly infeasible | observed edge k/n | predicted edge k*/n | predicted inside bracket | observed / predicted |")
    print("|---|---|---|---|---|---|---|")
    for n, s, obs, pred, lo, hi in edges:
        br = f"{lo:.2f} – {hi:.2f}" if lo is not None and hi is not None else "–"
        inside = ("yes" if lo < pred < hi else "no") if (lo is not None and hi is not None and pred) else "–"
        ratio = f"{obs / pred:.2f}" if obs and pred else "–"
        ob = f"{obs:.3f}" if obs else "–"
        print(f"| {n} | {s} | {br} | {ob} | {pred:.3f} | {inside} | {ratio} |")

if __name__ == "__main__":
    main()
