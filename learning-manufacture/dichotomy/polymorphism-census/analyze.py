"""Aggregate main.jsonl + derive.json + core.json -> table rows (markdown) and agreement matrix."""
import json, math, statistics as st, sys
from collections import defaultdict
from rules import make_rules, ingredients
import numpy as np

BUDGET = 200000
rows = [json.loads(l) for l in open('main.jsonl')]
der = {d['rule']['name']: d for d in json.load(open('derive.json'))}
try: core = json.load(open('core.json'))
except Exception: core = {}

cell = defaultdict(list)
for r in rows: cell[(r['rule'], r['D'], r['n'])].append(r)

def series(name, D):
    out = []
    for n in (60, 90, 120, 150, 180, 240):
        rs = cell.get((name, D, n))
        if not rs: continue
        cen = lambda r: r['status'] != 'ok' and r['conflicts'] >= 20000   # wall-clock stops with <20k conflicts = harness (order-heuristic) artefact
        cs = [max(BUDGET, r['conflicts']) if cen(r) else r['conflicts'] for r in rs]
        bad = sum(cen(r) for r in rs)
        wall = sum(r['status'] != 'ok' and r['conflicts'] < 20000 and r.get('method') == 'order' for r in rs)
        out.append((n, st.median(cs), bad, len(rs), wall))
    return out

def fit(ser):
    pts = [(n, m) for n, m, bad, tot, _ in ser if bad * 2 < tot and m > 0]
    if len(pts) < 3: return None
    x = np.array([p[0] for p in pts], float); y = np.log(np.array([max(1, p[1]) for p in pts], float))
    def r2(X):
        A = np.vstack([X, np.ones_like(X)]).T; coef, res, *_ = np.linalg.lstsq(A, y, rcond=None)
        yh = A @ coef; ss = ((y - y.mean()) ** 2).sum()
        return coef[0], (1 - ((y - yh) ** 2).sum() / ss) if ss > 0 else 1.0
    be, re = r2(x); bp, rp = r2(np.log(x))
    return dict(exp_per30=math.exp(30 * be), exp_r2=re, pow=bp, pow_r2=rp)

def label(ser, f):
    if not ser: return 'n/a'
    if any(bad * 2 >= tot for n, m, bad, tot, _ in ser): return 'EXP'
    if any(w * 2 >= tot for n, m, bad, tot, w in ser): return 'wall'
    mx = max(m for n, m, *_ in ser)
    if mx <= 1000: return 'easy'
    if f and f['exp_r2'] > f['pow_r2'] and f['pow'] > 4: return 'EXP'
    if f and f['pow'] > 5: return 'EXP?'
    return 'poly'

def fmt(ser):
    s = []
    for n, m, bad, tot, cf in ser:
        t = f"{m:.0f}" if bad * 2 < tot else f"≥{BUDGET//1000}k"
        if bad: t += f"({bad}/{tot})"
        if cf: t += f"[wall {cf}]"
        s.append(f"{n}:{t}")
    return ' '.join(s)

R = make_rules(); table = []
for r in R:
    nm = r['name']; d = der[nm]
    best = None
    for D in (9, 12):
        ser = series(nm, D); f = fit(ser); lab = label(ser, f)
        rank = {'n/a': -1, 'easy': 0, 'poly': 1, 'wall': 1.5, 'EXP?': 2, 'EXP': 3}[lab]
        tail = ser[-1][1] if ser else 0
        key = (rank, ser[-1][0] if ser else 0, tail)
        if best is None or key > best[0]: best = (key, D, ser, f, lab)
    _, D, ser, f, lab = best
    pred = d['pred']
    meas_hard = lab in ('EXP', 'EXP?')
    if pred == 'P': agree = 'yes' if not meas_hard else 'NO (P but CDCL-hard)'
    else: agree = 'yes' if meas_hard else 'avg-easy'
    if lab == 'wall': agree = 'undetermined'
    ing = ingredients(r)
    method = next((x.get('method', 'count') for x in rows if x['rule'] == nm), '?')
    probes = [x['collapse_probe'] for x in rows if x['rule'] == nm and 'collapse_probe' in x]
    cp = f"{sum(p[0] for p in probes)}/{sum(p[1] for p in probes)}" if probes else ''
    table.append(dict(name=nm, lang=d['lang_top'], consts=d['consts'], cls=d['why'], pred=pred, D=D, ser=fmt(ser), fit=f,
                      lab=lab, agree=agree, ing=ing, method=method, collapse=cp, core=core.get(nm)))

json.dump(table, open('table.json', 'w'), indent=0, default=str)
for t in table:
    f = t['fit']; fs = f"×{f['exp_per30']:.2f}/30 R²{f['exp_r2']:.2f}; n^{f['pow']:.1f} R²{f['pow_r2']:.2f}" if f else '-'
    print(f"{t['name']:32s} {t['pred']:7s} {t['lab']:5s} {t['agree']:10s} D={t['D']} {t['method']:5s} cp={t['collapse']:6s} {t['ser']} | {fs} | core {t['core']}")
