"""Exp 3 table: lambda=4 BSF (M=10) combining the original exp3_main.log (budget 5e5) with the new runs."""
import json, numpy as np, statistics as st
from fit import fit
rows = {}
for l in open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..', 'bsf-comparison', 'exp3_main.log')):
    if l.startswith('{'):
        r = json.loads(l)
        if r['lam'] == 4: r['budget'] = 500000; rows[(r['P'], r['k'], 500000)] = r
for l in open('exp3_bsf.jsonl'):
    r = json.loads(l); rows[(r['P'], r['k'], r['budget'])] = r
best = {}
for (P, k, b), r in rows.items():   # per instance: prefer a solved run, else the largest censoring budget
    cur = best.get((P, k))
    if cur is None or (r['res'] and not cur['res']) or (not r['res'] and not cur['res'] and r['budget'] > cur['budget']): best[(P, k)] = r
pts = []
for P in sorted({p for p, _ in best}):
    rs = [r for (p, _), r in best.items() if p == P]
    vals = [r['conflicts'] if r['res'] else r['budget'] for r in rs]; uns = sum(1 for r in rs if not r['res'])
    ver = all(r['verified'] for r in rs if r['res'])
    print(f"| {P} | {P*10//4} | {len(rs)} | {st.median(vals):,.0f}{' (lower bound)' if 2*uns >= len(rs) else ''} | {uns} | {sorted(vals)} | {ver} |")
    pts.append((P, st.median(vals), uns, len(rs)))
for lo, hi in [(16, 64), (16, 72), (16, 80), (32, 80)]:
    sel = [(P, m) for P, m, u, n in pts if lo <= P <= hi]
    f = fit(*zip(*sel)); print(f"P {lo}-{hi}: power P^{f['pow'][0]:.2f} R2={f['pow'][1]:.3f} | exp x{np.exp(16*f['exp'][0]):.2f}/+16 R2={f['exp'][1]:.3f}")
