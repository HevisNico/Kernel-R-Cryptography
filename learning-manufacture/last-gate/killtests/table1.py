import os
import json, collections, numpy as np
recs = {}
for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'logs', 't1_raw.jsonl')):
    r = json.loads(l); recs[(r['n'], r['d'], r['fam'], r['seed'])] = r
cells = collections.defaultdict(list)
for r in recs.values(): cells[(r['d'], r['fam'], r['n'])].append(r)
def fmt(x): return f"{x/1e6:.2f}M" if x >= 1e6 else (f"{x/1e3:.1f}k" if x >= 1e3 else str(int(x)))
print("d fam n | #unsat (covers) | girth | CaDiCaL solved, med conf, med s | MiniSat solved, med conf, med s | DRAT lemmas med")
for k in sorted(cells):
    rs = cells[k]; un = [r for r in rs if not r.get('exact_cover')]
    out = [f"{k[0]} {k[1]} {k[2]} | {len(un)} ({len(rs)-len(un)}) | {rs[0]['girth']}"]
    for s in ('cadical', 'minisat'):
        v = [r[s] for r in un if s in r]
        out.append(f"{sum(x['res'] is False for x in v)}/{len(v)}, {fmt(np.median([x['conf'] for x in v]))}, {np.median([x['time'] for x in v]):.2f}")
    dl = [r['cadical'].get('drat_lemmas') for r in un if r['cadical'].get('drat_lemmas')]
    out.append(fmt(np.median(dl)) if dl else '-')
    print(' | '.join(out))
