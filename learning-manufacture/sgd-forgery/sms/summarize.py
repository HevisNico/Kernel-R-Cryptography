"""Summarise the runs of forgery_sms.py into markdown tables (runs/ and runs_scaling/)."""
import glob, json, os, statistics, sys
from collections import Counter

ORDER = ["T0", "T1", "D2", "D1", "QO", "QT", "U1", "U0"]

def load(path):
    L = [json.loads(l) for l in open(path)]
    return L[0]["header"], L[1:]

def row(h, R):
    c = Counter(r["verdict"] for r in R)
    ts = [r["milp_s"] for r in R if "milp_s" in r]
    den = c["T0"] + c["T1"] + c["D1"] + c["D2"]; und = c["U0"] + c["U1"]; q = c["QO"] + c["QT"]
    med = f"{statistics.median(ts):.2f}" if ts else "–"
    return c, den, und, q, med

def robust(base):
    """Tables per dataset over seeds: runs_robust/{format}_k{K}_s{seed}.jsonl, plus the seed-0 SMS
    runs of runs/ for the same vocabulary sizes."""
    import re as _re
    groups = {}
    for p in glob.glob(os.path.join(base, "runs_robust", "*.jsonl")):
        m = _re.match(r"(\w+)_k(\d+)_s(\d+)\.jsonl", os.path.basename(p))
        if not m: continue
        L = [json.loads(l) for l in open(p)]
        if len(L) < 2: continue
        groups.setdefault((m.group(1), int(m.group(2))), []).append((int(m.group(3)), L[0]["header"], L[1:]))
    for k in (50, 200, 500, 1000, 2000, 0):
        p = os.path.join(base, "runs", f"vocab_{k}.jsonl")
        if os.path.exists(p) and ("sms", k) in {g for g in groups} | {("sms", k)}:
            L = [json.loads(l) for l in open(p)]
            groups.setdefault(("sms", k), []).append((0, L[0]["header"], L[1:]))
    out = []
    for ds in ("sms", "youtube", "sentiment"):
        keys = sorted([k for (d, k) in groups if d == ds], key=lambda k: k or 10**9)
        if not keys: continue
        h0 = groups[(ds, keys[0])][0][1]
        out.append(f"**{ds}** ({h0['messages']} distinct texts)")
        out.append("")
        out.append("| words | seeds | examples | deniable | undeniable | undecided | undecided per seed | median solver s | train acc. |")
        out.append("|---|---|---|---|---|---|---|---|---|")
        for k in keys:
            G = sorted(groups[(ds, k)], key=lambda g: g[0])
            R = [r for _, _, RR in G for r in RR]
            c = Counter(r["verdict"] for r in R)
            den = c["T0"] + c["T1"] + c["D1"] + c["D2"]; und = c["U0"] + c["U1"]; q = c["QO"] + c["QT"]
            per = ", ".join(f"{sum(1 for r in RR if r['verdict'] in ('QO', 'QT'))} of {len(RR)}" for _, _, RR in G)
            ts = [r["milp_s"] for r in R if "milp_s" in r]
            med = f"{statistics.median(ts):.2f}" if ts else "–"
            acc = statistics.mean(h["train_acc"] for _, h, _ in G)
            words = G[0][1]["features"]
            out.append(f"| {words} | {len(G)} | {len(R)} | {den} | {und} | {q} | {per} | {med} | {acc:.3f} |")
        out.append("")
    print("\n".join(out))

def main(base):
    out = []
    files = sorted(glob.glob(os.path.join(base, "runs", "vocab_*.jsonl")),
                   key=lambda p: (int(p.split("_")[-1].split(".")[0]) or 10**9))
    out.append("| features | messages | updates | train acc. | featureless | " + " | ".join(ORDER) + " | deniable | undeniable | undecided | median solver s |")
    out.append("|" + "---|" * (len(ORDER) + 9))
    for p in files:
        h, R = load(p); c, den, und, q, med = row(h, R)
        out.append(f"| {h['features']} | {h['messages']} | {h['updates']} | {h['train_acc']:.3f} | {h['featureless']} | "
                   + " | ".join(str(c[k]) for k in ORDER) + f" | {den} | {und} | {q} | {med} |")
    sc = sorted(glob.glob(os.path.join(base, "runs_scaling", "n*_k*.jsonl")),
                key=lambda p: int(os.path.basename(p)[1:].split("_")[0]))
    if sc:
        out.append("")
        out.append("| messages | features | updates | " + " | ".join(ORDER) + " | undecided | median solver s |")
        out.append("|" + "---|" * (len(ORDER) + 5))
        for p in sc:
            h, R = load(p); c, den, und, q, med = row(h, R)
            out.append(f"| {h['messages']} | {h['features']} | {h['updates']} | " + " | ".join(str(c[k]) for k in ORDER) + f" | {q} | {med} |")
    print("\n".join(out))

if __name__ == "__main__":
    here = os.path.dirname(os.path.abspath(__file__))
    if len(sys.argv) > 1 and sys.argv[1] == "--robust":
        robust(here)
    else:
        main(sys.argv[1] if len(sys.argv) > 1 else here)
