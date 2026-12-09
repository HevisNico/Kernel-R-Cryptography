"""Summary of runs/*.jsonl from gradient_sis.py lattice: shortest vector of L(A) found (best of
LLL, BKZ-10, BKZ-20) for real updates and the two null models."""
import glob, json, os, statistics as st, sys
here = os.path.dirname(os.path.abspath(__file__))
recs = [json.loads(l) for f in sorted(glob.glob(os.path.join(here, "runs", "*.jsonl"))) for l in open(f) if l.strip()]
def best(r, m):
    v = [r[k]["l2"] for k in r if k.startswith(m + "_b") and r[k] and r[k]["l2"]]
    return min(v) if v else None
groups = {}
for r in recs: groups.setdefault((r["source"], r["r"], r["N"], r["k"]), []).append(r)
print("| source | r | N | k | draws | max abs entry (median) | zero rows (total) | duplicate pairs (total) | uniform: GH / found | shuffled: found | real: found | real / uniform | real / shuffled |")
print("|---|---|---|---|---|---|---|---|---|---|---|---|---|")
tot = dict(n=0, ru=0, rs_lt=0, rs_eq=0, rs_gt=0); ratios_u = []; ratios_s = []
for key in sorted(groups, key=lambda x: (x[0], x[1], x[2])):
    g = groups[key]
    R = [best(r, "real") for r in g]; S = [best(r, "shuffled") for r in g]; U = [best(r, "uniform") for r in g]
    ok = [i for i in range(len(g)) if R[i] and S[i] and U[i]]
    for i in ok:
        tot["n"] += 1; tot["ru"] += R[i] < U[i]
        tot["rs_lt"] += R[i] < S[i] - 1e-9; tot["rs_eq"] += abs(R[i] - S[i]) <= 1e-9; tot["rs_gt"] += R[i] > S[i] + 1e-9
        ratios_u.append(R[i] / U[i]); ratios_s.append(R[i] / S[i])
    med = lambda xs: st.median([xs[i] for i in ok])
    print(f"| {key[0]} | {key[1]} | {key[2]} | {key[3]} | {len(ok)} | {st.median(r['max_abs'] for r in g):.0f} | "
          f"{sum(r['zero_rows'] for r in g)} | {sum(r['dup_pairs'] for r in g)} | {g[0]['gh']:.1f} / {med(U):.2f} | {med(S):.2f} | {med(R):.2f} | "
          f"{st.median([R[i] / U[i] for i in ok]):.2f} | {st.median([R[i] / S[i] for i in ok]):.2f} |")
print()
print(f"Instances: {tot['n']}. Real shorter than uniform: {tot['ru']}. Real vs shuffled: shorter {tot['rs_lt']}, equal {tot['rs_eq']}, longer {tot['rs_gt']}.")
print(f"Median ratio real/uniform: {st.median(ratios_u):.2f}; median ratio real/shuffled: {st.median(ratios_s):.2f}.")
