import sys, json
from multiprocessing import Pool
from t1 import job
jobs = []
for n in (180, 210, 240, 300, 360):
    for fam in ('rand', 'girth'): jobs += [(n, 4, fam, s) for s in range(6)]
jobs += [(150, 5, 'girth', s) for s in (4, 5, 6, 7)]
jobs += [(180, 5, 'rand', s) for s in range(5)] + [(180, 5, 'girth', s) for s in range(4)]
with Pool(int(sys.argv[2])) as p, open(sys.argv[1], 'a') as f:
    for rec in p.imap_unordered(job, jobs):
        f.write(json.dumps(rec) + '\n'); f.flush()
        c = rec['cadical']; m = rec.get('minisat', {})
        print(rec['n'], rec['d'], rec['fam'], rec['seed'], 'g', rec['girth'], 'cad', c['res'], c['conf'], c['time'], 'mini', m.get('res'), m.get('conf'), m.get('time'), flush=True)
