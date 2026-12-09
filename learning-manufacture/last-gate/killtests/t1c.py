import sys, json
from multiprocessing import Pool
from t1 import job
done = set()
for l in open(sys.argv[1]):
    r = json.loads(l); done.add((r['n'], r['d'], r['fam'], r['seed']))
jobs = [(180, 5, 'rand', s) for s in range(4)] + [(180, 5, 'girth', s) for s in range(3)] + [(150, 5, 'girth', s) for s in (4, 5)]
jobs += [(300, 4, 'girth', s) for s in range(6)] + [(360, 4, 'rand', s) for s in range(4)]
jobs = [j for j in jobs if j not in done]
print('jobs', jobs, flush=True)
with Pool(int(sys.argv[2])) as p, open(sys.argv[1], 'a') as f:
    for rec in p.imap_unordered(job, jobs):
        f.write(json.dumps(rec) + '\n'); f.flush()
        c = rec['cadical']; m = rec.get('minisat', {})
        print(rec['n'], rec['d'], rec['fam'], rec['seed'], 'g', rec['girth'], 'cad', c['res'], c['conf'], c['time'], 'mini', m.get('res'), m.get('conf'), m.get('time'), flush=True)
