#!/usr/bin/env python3
"""Aggregate results.jsonl / fixed_d.jsonl into markdown tables (printed to stdout)."""
import json, os, collections
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
R0 = [json.loads(l) for l in open(os.path.join(HERE, "results.jsonl"))]
seen = {}; [seen.setdefault((r["pred"], r["p"], r["delta"], r["n"], r["seed"]), r) for r in R0]
R = list(seen.values())
groups = collections.defaultdict(list)
for r in R:
    groups[(r["pred"], r["p"], r["delta"], r["n"])].append(r)

def fmt_ns(rs):
    out = []
    for r in rs:
        out.append(str(r["ns"]) if r["ns"] is not None else f">{r['ns_lb']}")
    return " ".join(out)

for pred in ["xorand", "maj5"]:
    for p in sorted({k[1] for k in groups if k[0] == pred}):
        print(f"\n### {pred}, field GF({p})\n")
        for delta in sorted({k[2] for k in groups if k[0] == pred and k[1] == p}):
            ns_ = sorted(k[3] for k in groups if k[:3] == (pred, p, delta))
            ax = sorted({r["axdeg"] for k in groups if k[:3] == (pred, p, delta) for r in groups[k]})
            print(f"\n**Δ = {delta}** (axiom degree {ax})\n")
            print("| n | m | #inst | PC degree (each instance) | mean PC | NS degree (each) | largest matrix (rows x cols) | max secs/inst |")
            print("|---|---|---|---|---|---|---|---|")
            xs, ys = [], []
            for n in ns_:
                rs = groups[(pred, p, delta, n)]
                pcs = [r["pc"] if r["pc"] is not None else None for r in rs]
                pcs_s = " ".join(str(x) if x is not None else f">{r['pc_lb']}" for x, r in zip(pcs, rs))
                good = [x for x in pcs if x is not None]
                mean = np.mean(good) if good else float("nan")
                big = max(((int(u["maxrows"]), int(u["N"])) for r in rs for u in r["runs"]), key=lambda t: t[0] * t[1])
                secs = max(sum(float(u["secs"]) for u in r["runs"]) for r in rs)
                print(f"| {n} | {rs[0]['m']} | {len(rs)} | {pcs_s} | {mean:.2f} | {fmt_ns(rs)} | {big[0]} x {big[1]} | {secs:.1f} |")
                if len(good) == len(rs):
                    xs += [n] * len(good); ys += good
            if len(set(xs)) >= 2:
                a, b = np.polyfit(xs, ys, 1)
                print(f"\nLeast-squares fit PC ≈ {a:.4f}·n + {b:.2f} (n = {min(xs)}..{max(xs)}, {len(xs)} instances)")

FD = os.path.join(HERE, "fixed_d.jsonl")
if os.path.exists(FD):
    print("\n### Fixed-degree tests at larger n (is a degree-d refutation still found?)\n")
    print("| pred | field | Δ | n | d | refuted / instances | N (cols) | max rows | max secs |")
    print("|---|---|---|---|---|---|---|---|---|")
    g = collections.defaultdict(list)
    for l in open(FD):
        r = json.loads(l); g[(r["pred"], r["p"], r["delta"], r["n"], r["d"])].append(r)
    for k in sorted(g):
        rs = g[k]
        print(f"| {k[0]} | GF({k[1]}) | {k[2]} | {k[3]} | {k[4]} | {sum(r['pc']=='1' for r in rs)}/{len(rs)} | {rs[0]['N']} | {max(int(r['maxrows']) for r in rs)} | {max(float(r['secs']) for r in rs):.1f} |")

PL = os.path.join(HERE, "planted.jsonl")
if os.path.exists(PL):
    print("\n### Planted (satisfiable) instances: codimension of the degree-d closure\n")
    print("| pred | field | Δ | n | d | codim of V_d in P_<=d | linear facts derived (of n) | rounds | secs |")
    print("|---|---|---|---|---|---|---|---|---|")
    for l in open(PL):
        r = json.loads(l)
        print(f"| {r['pred']} | GF({r['p']}) | {r['delta']} | {r['n']} | {r['d']} | {r['codim']} | {r['pivdeg'].split(',')[1]} | {r['rounds']} | {float(r['secs']):.1f} |")
