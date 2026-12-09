"""Summaries of the JSONL outputs. Usage: python3 summ.py file.jsonl [file2.jsonl ...]"""
import sys, json, collections
import numpy as np
rows = [json.loads(l) for f in sys.argv[1:] for l in open(f)]
groups = collections.defaultdict(list)
for r in rows:
    groups[(r['attack'], r.get('radius'), r['c'], r['n'])].append(r)
for (a, rad, c, n), v in sorted(groups.items(), key=lambda kv: (kv[0][0], str(kv[0][1]), kv[0][2], kv[0][3])):
    N = np.median([r['N'] for r in v]); M = np.median([r['M'] for r in v])
    head = f"{a:<6} {'' if rad is None else 'r=' + str(rad):<4} c={c:<5} n={n:<6} keys={len(v):<3} |W|~{N:<7.0f} triples~{M:<7.0f}"
    if a in ('lp', 'sa1', 'probe'):
        ok = [r for r in v if r.get('frac') == r.get('frac') and r.get('frac') is not None]
        print(head, f"lived cover returned {sum(r['hit'] for r in v)}/{len(v)}  "
              f"integral, i.e. some exact cover {sum(r.get('frac') == 0 for r in v)}/{len(v)}  " +
              f"fractional coords {np.mean([r['frac'] for r in ok]) if ok else float('nan'):.4f}  "
              f"mean x on P {np.mean([r['xP'] for r in ok if 'xP' in r]) if ok else float('nan'):.3f}  "
              f"failed solves {len(v) - len(ok)}  median t {np.median([r['t'] for r in v]):.1f}s")
    else:
        for mode in ('ones', 'max', 'centre'):
            vv = [r[mode] for r in v if mode in r]
            if vv:
                print(head, f"{mode:<6} cover {sum(x['cover'] for x in vv)}/{len(vv)}  lived {sum(x['lived'] for x in vv)}/{len(vv)}  "
                      f"median LP solves {np.median([x['solves'] for x in vv]):.0f}  median t {np.median([x['t'] for x in vv]):.1f}s")
