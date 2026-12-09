# Task 1: CDCL hardness (cadical153 with DRAT, minisat22) of the natural exact-cover CNF on filtered random d-regular
# 3-uniform curricula, families 'rand' (configuration model) and 'girth' (switchings: linear, Berge-triangle-free if reached).
import sys, random, time, json, threading
from multiprocessing import Pool
from common import *
from pysat.solvers import Solver
CONF = 2_000_000; TLIM = 120.0
def run_solver(name, cls, proof):
    s = Solver(name=name, bootstrap_with=cls, with_proof=proof) if proof else Solver(name=name, bootstrap_with=cls)
    s.conf_budget(CONF); timer = threading.Timer(TLIM, s.interrupt); timer.start(); t = time.time()
    r = s.solve_limited(expect_interrupt=True); dt = time.time() - t; timer.cancel()
    st = s.accum_stats(); out = dict(res=r, conf=st['conflicts'], dec=st['decisions'], time=round(dt, 3))
    if proof and r is False:
        P = s.get_proof(); lem = [l for l in P if not l.startswith('d')]
        out['drat_lemmas'] = len(lem); out['drat_lits'] = sum(len(l.split()) - 1 for l in lem)
    s.delete(); return out
def make(n, d, fam, seed):
    rng = random.Random(1000003 * n + 7919 * d + seed + (500 if fam == 'girth' else 0))
    tries = 0
    while True:
        tries += 1; C = regular(n, d, rng)
        if fam == 'girth':
            C, ok3 = girth_switch(n, d, C, 3, rng, max_steps=20000)
            if not ok3:
                C, ok2 = girth_switch(n, d, C, 2, rng, max_steps=20000)
        if filters_ok(n, C): return C, tries
def job(arg):
    n, d, fam, seed = arg; t = time.time()
    C, tries = make(n, d, fam, seed); tg = time.time() - t
    g = berge_girth(n, C, 3)
    cls = natural_cnf(n, C)
    rec = dict(n=n, d=d, fam=fam, seed=seed, girth=g, gen_tries=tries, gen_time=round(tg, 1))
    rec['cadical'] = run_solver('cadical153', cls, True)
    if rec['cadical']['res'] is True: rec['exact_cover'] = True; return rec
    rec['minisat'] = run_solver('minisat22', cls, False)
    return rec
if __name__ == '__main__':
    ns = [int(x) for x in sys.argv[1].split(',')]; ds = [int(x) for x in sys.argv[2].split(',')]
    fams = sys.argv[3].split(','); K = int(sys.argv[4]); outf = sys.argv[5]
    args = [(n, d, fam, s) for n in ns for d in ds for fam in fams for s in range(K)]
    with Pool(4) as p, open(outf, 'a') as f:
        for rec in p.imap_unordered(job, args):
            f.write(json.dumps(rec) + '\n'); f.flush()
            c = rec['cadical']; m = rec.get('minisat', {})
            print(rec['n'], rec['d'], rec['fam'], rec['seed'], 'g', rec['girth'], 'cad', c['res'], c['conf'], c['time'], 'mini', m.get('res'), m.get('conf'), m.get('time'), flush=True)
