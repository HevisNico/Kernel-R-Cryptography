import json, sys, collections, statistics as st, glob
def load(f): return [json.loads(l) for l in open(f) if l.strip()]
D = 'logs/'
# E1
rows = load(D + 'e1_binding.jsonl'); print('E1', rows[0]); rows = rows[1:]
g = collections.defaultdict(list)
for r in rows: g[(r['n'], r['D'])].append(r)
print('n D | inst | unique-past frac | mean #pasts (cap40) | min dist (vars) median | min switch (lessons) median | free vars mean | 1-var switches mean')
for k in sorted(g):
    L = g[k]
    u = sum(1 for r in L if r['npasts'] == 1) / len(L)
    md = [r['mindist'] for r in L if r['mindist'] is not None]
    ms = [r['minswitch'] for r in L if r['minswitch'] is not None]
    print(k, len(L), round(u, 2), round(st.mean(r['npasts'] for r in L), 1),
          st.median(md) if md else '-', st.median(ms) if ms else '-',
          round(st.mean(r['free_vars'] for r in L), 2), round(st.mean(r['single_switch_vars'] for r in L), 2))
# E2
rows = load(D + 'e2_swaps.jsonl')
print('\nE2 random/planted s_b: local coverage and lived')
c = collections.Counter((r['kind'], r['n'], r['D'], r['local_cov'], r['lived']) for r in rows if r['kind'] != 'swap')
for k in sorted(c): print(k, c[k])
print('E2 swaps of planted s_b: (removed type, same constraint) -> counts of (local_cov, lived)')
c = collections.defaultdict(collections.Counter)
for r in rows:
    if r['kind'] == 'swap': c[(r['removed'], r['same_constraint'])][(r['local_cov'], r['lived'])] += 1
for k in sorted(c): print(k, dict(c[k]))
# E3
for f in sorted(glob.glob(D + 'e3_*.jsonl')):
    rows = load(f)
    if not rows: continue
    print('\nE3', f.split('/')[-1])
    g = collections.defaultdict(list)
    for r in rows: g[r['n']].append(r)
    print('n | inst | conf UNSAT random (med) | conf SAT planted (med) | vote acc | walk ok | LP feas planted/random | GF2 solv p/r | UP no-conflict p/r | gadget CDCL random med | tw ub med | MUS random med')
    for n in sorted(g):
        L = g[n]
        def fr(key):
            v = [r[key] for r in L if key in r and r[key] is not None]
            return '%d/%d' % (sum(1 for x in v if x), len(v)) if v else '-'
        def med(key):
            v = [r[key] for r in L if key in r and r[key] is not None and not isinstance(r[key], list)]
            return st.median(v) if v else '-'
        print(n, len(L), med('conf_unsat_random'), med('conf_sat_planted'), round(st.mean(r['vote_acc'] for r in L), 3),
              fr('walk_planted_ok'), fr('lp_planted') + ' ' + fr('lp_random'), fr('gf2_planted') + ' ' + fr('gf2_random'),
              fr('up_planted') + ' ' + fr('up_random'), med('gadget_cdcl_random'), med('tw_ub'), med('mus_random'))
