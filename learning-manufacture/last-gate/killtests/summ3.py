import os
import json, collections, numpy as np
rows = collections.defaultdict(list)
for f in ('t3_raw.jsonl', 't3c_d4.jsonl', 't3c_d5.jsonl', 't3k.jsonl'):
    try: L = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'logs', f)).read().strip().split('\n')
    except FileNotFoundError: continue
    for l in L:
        if not l.strip(): continue
        r = json.loads(l); log = r.get('log', [])
        ps = [x for x in log if x.startswith('proof_size')]
        ps = int(ps[0].split('=')[1].split()[0]) if ps else None
        cl = [x for x in log if 'REFUTED' in x]; cl = int(cl[0].split('clauses=')[1].split()[0]) if cl else r.get('clauses')
        rows[(r['d'], r['fam'], r['n'])].append((r['width'], r.get('kappa1'), cl, ps, r.get('wtime'), str(r['girth'])))
for k in sorted(rows):
    v = rows[k]
    print(f"d={k[0]} {k[1]:5s} n={k[2]:3d} girth={set(x[5] for x in v)} inst={len(v)} width={sorted(set(x[0] for x in v), key=str)} "
          f"kappa1={[x[1] for x in v if x[1] is not None]} sat_clauses={[x[2] for x in v]} proof_size={[x[3] for x in v if x[3]]} t={[x[4] for x in v]}")
