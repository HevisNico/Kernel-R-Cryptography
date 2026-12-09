"""Summary of runs_cheater/ (cheater.py)."""
import glob, json, os, re
from collections import Counter, defaultdict
here = os.path.dirname(os.path.abspath(__file__))
rows = []
for f in sorted(glob.glob(os.path.join(here, "runs_cheater", "*", "*.jsonl"))):
    b = os.path.basename(f); part = os.path.basename(os.path.dirname(f))
    grp = ("synthetic n=" + re.match(r"syn_n(\d+)", b).group(1)) if part == "law" else b.split("_")[0]
    for l in open(f):
        if l.strip(): r = json.loads(l); r["grp"] = grp; rows.append(r)
def line(k, R):
    pn = Counter(r["exact_pn"] for r in R); cert = [r for r in R if r["exact_pn"] == "infeasible"]
    up = Counter(r["UP"] for r in cert)
    return (f"| {k} | {len(R)} | {sum(r['EX'] for r in R)} | {pn['sat']} / {pn['infeasible']} / {pn['unknown']} | "
            f"{up['D']} / {up['U0']} / {up['Q']} | {sum(r['PORT'] for r in cert)} | {sum(r['PORT'] for r in R)} |")
print("| group | writers | counters exact forgery built (body passes as is) | counters exact: feasible / infeasible / undecided | certified writers, second door: cheat found / impossible by counting / not found | certified writers, single door: cheat found | all writers, single door: cheat found |")
print("|---|---|---|---|---|---|---|")
g = defaultdict(list)
for r in rows: g[r["grp"]].append(r)
for k in sorted(g): print(line(k, g[k]))
print(line("all", rows))
pt = Counter((r["exact_pn"], r.get("port_target")) for r in rows if r["PORT"])
print("\nSingle-door cheats found, by counters-exact status and target:", dict(pt))
