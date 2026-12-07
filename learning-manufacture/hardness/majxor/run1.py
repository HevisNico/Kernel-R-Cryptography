"""usage: run1.py cfg r n delta seed timelimit
cfgs: cms_plain (aux CNF, xor=0) | cadical (aux CNF) | cms_gj_xor (native XOR + MAJ clauses, GJ on)
      | cms_gj_cnf (aux CNF, XOR detection + GJ on) | cadical_canon (canonical CNF over x only)"""
import sys, json, time, os, re, tempfile
from gen import gen, aux_cnf, xor_enc, canon_cnf
cfg, r, n, delta, seed, tl = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5]), float(sys.argv[6])
S, y = gen(n, delta, seed, r)
res = dict(cfg=cfg, r=r, n=n, delta=delta, seed=seed)
if cfg.startswith('cadical'):
    from pysat.solvers import Solver
    import threading
    cnf = canon_cnf(S, y, r) if cfg == 'cadical_canon' else aux_cnf(n, S, y, r)
    s = Solver(name='cadical153', bootstrap_with=cnf)
    timer = threading.Timer(tl, lambda: s.interrupt()); timer.start()
    t = time.time(); a = s.solve_limited(expect_interrupt=True); el = time.time() - t
    timer.cancel(); st = s.accum_stats()
    res.update(time=el, answer={True: 'SAT', False: 'UNSAT', None: 'TIMEOUT'}[a], conflicts=st.get('conflicts'))
else:
    import pycryptosat
    tmp = tempfile.TemporaryFile(mode='w+b'); sys.stdout.flush()
    saved = os.dup(1); os.dup2(tmp.fileno(), 1)
    opts = {'xor': '0'} if cfg == 'cms_plain' else {'autodisablegauss': '0', 'maxmatrixrows': '100000', 'maxmatrixcols': '100000', 'maxnummatrices': '10'}
    s = pycryptosat.Solver(verbose=1, time_limit=tl, options=opts)
    if cfg == 'cms_gj_xor':
        cls, xors = xor_enc(n, S, y, r); s.add_clauses(cls)
        for vs, rhs in xors: s.add_xor_clause(vs, rhs)
    else:
        s.add_clauses(aux_cnf(n, S, y, r))
    t = time.time(); a, _ = s.solve(); el = time.time() - t
    del s
    sys.stdout.flush(); os.dup2(saved, 1)
    tmp.seek(0); out = tmp.read().decode(errors='replace')
    confl = re.findall(r'c \[solve\].*?confl:\s*([0-9]+)', out)
    res.update(time=el, answer={True: 'SAT', False: 'UNSAT', None: 'TIMEOUT'}[a],
               conflicts=int(confl[-1]) if confl else None,
               gauss_matrices=sum(int(k) for k in re.findall(r'Using (\d+) matrices', out)))
print(json.dumps(res))
