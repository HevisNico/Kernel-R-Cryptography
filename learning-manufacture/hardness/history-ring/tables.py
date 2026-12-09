"""Aggregate results/*.jsonl into the markdown tables of results.md."""
import json, sys, re, math, os
HERE = os.path.dirname(os.path.abspath(__file__))
from math import comb
from collections import Counter
def load(f):
    try: return [json.loads(l) for l in open(os.path.join(HERE, f))]
    except FileNotFoundError: return []
def kstar(d):
    if d.get('Kstar') is not None: return d['Kstar'], 'exact'
    if d.get('mcmc_mean') is not None: return d['mcmc_mean'], 'mcmc'
    return None, None
def Dval(d, p):
    D = d.get('D%d' % p); last = d.get('lastD%d' % p, 0)
    if isinstance(D, int): return D, D, str(D)
    return last + 1, None, '>=%d' % (last + 1)   # lower bound (closure at last+1 aborted or Dmax reached)
def H(d, p):
    piv = d.get('piv%d' % p); fac = d.get('profile') or d.get('faces')
    if not piv or not fac or len(fac) < len(piv): return None
    N = [sum(fac[:k + 1]) for k in range(len(piv))]; P = [sum(piv[:k + 1]) for k in range(len(piv))]
    return [N[k] - P[k] for k in range(len(piv))], N
def ival(d, key):
    m = re.search(key + r'=(\d+)', d['info']); return int(m.group(1)) if m else None
def forge_table(groups):
    print('| target m | inst | mean m | mean E | mean nu | mean K* (src) | D_F2 counts | D_F3 counts | mean D_F2/K* | mean D_F3/K* | max D/K* |')
    print('|---|---|---|---|---|---|---|---|---|---|---|')
    for tag, rows in groups:
        if not rows: continue
        ms = [ival(d, 'm') for d in rows]; Es = [ival(d, 'E') for d in rows]
        nus = [d['nu'] for d in rows if d.get('nu')]
        ks = [kstar(d) for d in rows]; src = ','.join(sorted(set(s for _, s in ks if s)))
        r2 = []; r3 = []
        for d, (k, _) in zip(rows, ks):
            r2.append(Dval(d, 2)[0] / k); r3.append(Dval(d, 3)[0] / k)
        c2 = Counter(Dval(d, 2)[2] for d in rows); c3 = Counter(Dval(d, 3)[2] for d in rows)
        f = lambda c: ', '.join('%s:%d' % (k, v) for k, v in sorted(c.items()))
        print('| %s | %d | %.1f | %.1f | %s | %.2f (%s) | %s | %s | %.3f | %.3f | %.3f |' % (tag, len(rows), sum(ms) / len(ms), sum(Es) / len(Es),
              '%.1f' % (sum(nus) / len(nus)) if nus else '—', sum(k for k, _ in ks) / len(ks), src, f(c2), f(c3), sum(r2) / len(r2), sum(r3) / len(r3), max(r2 + r3)))
def per_instance(rows):
    print('| instance | m | E | nu | K* | D_F2 | D_F3 | H(k) of C_{D-1}, F2 | rho(top,1) | ring ambient 1-N(K-1)/N(K) | cube ambient |')
    print('|---|---|---|---|---|---|---|---|---|---|---|')
    for d in rows:
        k, src = kstar(d); h = H(d, 2); E = ival(d, 'E') or ival(d, 'vars')
        hs = rho = amb = cub = '—'
        if h:
            Hh, N = h; K = len(Hh) - 1; hs = str([int(x) for x in Hh])
            if K >= 1 and Hh[K]: rho = '%.3f' % ((Hh[K] - Hh[K - 1]) / Hh[K]); amb = '%.3f' % (1 - N[K - 1] / N[K])
            if K >= 1 and E: cub = '%.3f' % (1 - sum(comb(E, j) for j in range(K)) / sum(comb(E, j) for j in range(K + 1)))
        print('| %s | %s | %s | %s | %s | %s | %s | %s | %s | %s | %s |' % (d['file'].split('/')[-1].replace('.txt', ''), ival(d, 'm') or ival(d, 'points') or '', E, d.get('nu', '—'),
              ('%d' % k if src == 'exact' else '%.1f' % k) if k else '—', Dval(d, 2)[2], Dval(d, 3)[2], hs, rho, amb, cub))
if __name__ == '__main__':
    groups = [(t, load('results/%s.jsonl' % t)) for t in ('m30', 'm48', 'm60', 'm90')]
    print('### Natural-key far forgeries: summary\n'); forge_table(groups)
    for t, rows in groups:
        if rows: print('\n### %s per instance\n' % t); per_instance(rows)
    for t in ('sanity', 'gold'):
        rows = load('results/%s.jsonl' % t)
        if rows: print('\n### %s per instance\n' % t); per_instance(rows)
