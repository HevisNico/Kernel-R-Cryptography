"""Extra series: (a) k=4 three-ingredient rules at higher overlap (mean port degree D=20,28);
(b) exogenous clipped rules at low planted density rho so that ports are mostly unsaturated."""
import sys, json
from multiprocessing import Pool
import measure
from rules import make_rules
R = make_rules()
EXTRA = []
names_a = ['lived G t=1 C=1 clip k=4', 'lived G t=2 C=2 clip k=4', 'lived G t=1 C=2 clip k=4', 'lived G t=2 C=3 clip k=4']
for nm in names_a:
    r = dict(next(x for x in R if x['name'] == nm)); EXTRA.append((r, [24]))
for nm, rho in [('free clip2 k=3', 0.12), ('free clip3 k=3', 0.2), ('free clip2 k=4', 0.1)]:
    r = dict(next(x for x in R if x['name'] == nm)); r['rho'] = rho; r['name'] = nm + f' rho={rho}'; EXTRA.append((r, [9]))
RR = [e[0] for e in EXTRA]
measure.make_rules = lambda: RR
if __name__ == '__main__':
    pool = Pool(3); f = open('extra.jsonl', 'a')
    series = [(i, D) for i, (r, Ds) in enumerate(EXTRA) for D in Ds]
    active = {s: True for s in series}
    for n in [60, 90, 120, 150]:
        jobs = [(i, D, n, rep, 200000, 30) for (i, D) in series if active[(i, D)] for rep in range(5)]
        if not jobs: break
        res = pool.map(measure.job, jobs, chunksize=1)
        cnt = {}
        for row in res:
            f.write(json.dumps(row) + '\n'); key = (row['ri'], row['D']); cnt[key] = cnt.get(key, 0) + (row['status'] != 'ok')
        f.flush()
        for key, v in cnt.items():
            if v >= 3: active[key] = False
        print(f'n={n} done', flush=True)
