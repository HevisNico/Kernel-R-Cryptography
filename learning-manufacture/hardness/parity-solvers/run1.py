"""Run one solver configuration on one instance; prints a JSON line.
usage: run1.py config n delta seed timelimit
configs: cms_plain   CMS on canonical CNF, XOR detection + Gauss off (xor=0)       [plain CDCL]
         cms_gj_xor  CMS, native XOR clauses + AND-gate clauses, Gauss-Jordan on   [(b)]
         cms_gj_cnf  CMS on canonical CNF, XOR detection + Gauss-Jordan on          [(b')]
         cadical     CaDiCaL 1.5.3 (pysat) on canonical CNF                         [plain CDCL #2]
"""
import sys, json, time, os, re, tempfile
from gen import gen, canon_cnf, xor_encoding
cfg, n, delta, seed, tl = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5])
S, y = gen(n, delta, seed)
res = dict(cfg=cfg, n=n, delta=delta, seed=seed)
if cfg == 'cadical':
    from pysat.solvers import Solver
    import threading
    s = Solver(name='cadical153', bootstrap_with=canon_cnf(S, y))
    timer = threading.Timer(tl, lambda: s.interrupt()); timer.start()
    t = time.time(); r = s.solve_limited(expect_interrupt=True); el = time.time() - t
    timer.cancel()
    st = s.accum_stats()
    res.update(time=el, answer={True: 'SAT', False: 'UNSAT', None: 'TIMEOUT'}[r], conflicts=st.get('conflicts'))
else:
    import pycryptosat
    # capture C-level stdout (verbose stats) through fd redirection
    tmp = tempfile.TemporaryFile(mode='w+b'); sys.stdout.flush()
    saved = os.dup(1); os.dup2(tmp.fileno(), 1)
    opts = {}
    if cfg == 'cms_plain':
        opts = {'xor': '0'}
    else:
        opts = {'autodisablegauss': '0', 'maxmatrixrows': '100000', 'maxmatrixcols': '100000', 'maxnummatrices': '10'}
    s = pycryptosat.Solver(verbose=1, time_limit=tl, options=opts)
    if cfg == 'cms_gj_xor':
        cls, xors = xor_encoding(S, y, n)
        s.add_clauses(cls)
        for vs, rhs in xors: s.add_xor_clause(vs, rhs)
    else:
        s.add_clauses(canon_cnf(S, y))
    t = time.time(); r, _ = s.solve(); el = time.time() - t
    del s
    sys.stdout.flush(); os.dup2(saved, 1)
    tmp.seek(0); out = tmp.read().decode(errors='replace')
    confl = re.findall(r'c \[solve\].*?confl:\s*([0-9]+)', out)
    gauss = re.findall(r'c \[gauss\].*', out)
    res.update(time=el, answer={True: 'SAT', False: 'UNSAT', None: 'TIMEOUT'}[r],
               conflicts=int(confl[-1]) if confl else None,
               gauss_matrices=sum(int(k) for k in re.findall(r'Using (\d+) matrices', out)))
    if os.environ.get('DUMP'): print(out[-4000:], file=sys.stderr)
print(json.dumps(res))
