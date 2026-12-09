# Local filter: kappa1(C_F) (exact, repo's CEGAR) vs mu(F) = min #constraints of an unsat sub-CSP
# and mu(F) + |vars(T_min)|.  Derived: mu(F) <= kappa1(C_F) <= min_T (|T| + |vars T|) over unsat T.
import sys, random, itertools
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from gadget import *
from kappa_cegar import kappa1
pred, nv, m, trials, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
rng = random.Random(seed)
for t in range(trials):
    F = random_csp(pred, nv, m, rng)
    if csp_sat(F, nv): continue
    mu = None; ub = None
    for r in range(1, m + 1):
        for T in itertools.combinations(range(m), r):
            if not csp_sat([F[j] for j in T], nv):
                vs = len(set(v for j in T for v in F[j][0]))
                if mu is None: mu = r
                ub = r + vs if ub is None else min(ub, r + vs)
        if mu is not None and r >= mu + 2: break
    N, C, kind, ports = gadget(F, nv)
    k, it, S = kappa1(N, C, random.Random(0), tmax=300)
    print(f'{pred} nv={nv} m={m} ports={N}: mu(F)={mu}  kappa1(C_F)={k}  upper(|T|+|vars T|, |T|<=mu+2)={ub}', flush=True)
