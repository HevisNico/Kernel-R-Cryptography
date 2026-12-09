"""E4b [H + V]: counting-heuristic lower bound on certificates.
A subsystem C with k constraints on V variables, |F| of them fixed, has about 60^(V-|F|-k) solutions per assignment of
F (latin constraints). For C to *exclude* a value of F (presence of Var(v,g*) excludes the 59 other values of x_v;
absence of Con(j,a) excludes a), heuristically V - |F| - k < 0, i.e. k >= V - |F| + 1, on top of the rigorous core
condition (deg_C(u) != 1 for u outside F). We compute exactly (MILP, HiGHS) the least k of such an 'excess core'.
This is NOT a proof that certificates are that large (algebraic coincidences could force values with fewer
constraints); the deletion-minimal certificates of E1 are the empirical upper bound."""
import sys, random, json, time
sys.path.insert(0, '.')
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from a5lib import regular
from e4_core import make_linear

def excess_core(n, W, F, exclude=(), tlim=120):
    m = len(W); nv = m + n                     # x = [c_0..c_{m-1}, y_0..y_{n-1}]
    rows, lo, hi = [], [], []
    def add(coef, l, h):
        r = np.zeros(nv);
        for k, v in coef: r[k] += v
        rows.append(r); lo.append(l); hi.append(h)
    occ = [[] for _ in range(n)]
    for j, w in enumerate(W):
        for u in w: occ[u].append(j); add([(j, 1), (m + u, -1)], -np.inf, 0)      # c_j <= y_u
    for u in range(n):
        if u in F: continue
        add([(j, 1) for j in occ[u]] + [(m + u, -2)], 0, np.inf)                   # deg >= 2 y_u
    add([(j, 1) for u in F for j in occ[u] if j not in exclude], 1, np.inf)        # touches F
    add([(j, 1) for j in range(m)] + [(m + u, -1) for u in range(n)], -(len(F) - 1), np.inf)   # k >= V - |F| + 1
    for j in exclude: add([(j, 1)], 0, 0)
    A = np.array(rows)
    res = milp(c=np.r_[np.ones(m), np.zeros(n)], constraints=LinearConstraint(A, lo, hi), integrality=np.ones(nv),
               bounds=Bounds(0, 1), options=dict(time_limit=tlim))
    if res.x is None: return None
    return (int(round(res.fun)), bool(res.status == 0), round(float(res.mip_dual_bound), 1) if hasattr(res, 'mip_dual_bound') and res.mip_dual_bound is not None else None)

if __name__ == '__main__':
    d = int(sys.argv[1]); sizes = [int(v) for v in sys.argv[2].split(',')]; NT = int(sys.argv[3])
    rng = random.Random(4500 + d); out = open('logs/e4b_excess_d%d.jsonl' % d, 'a'); t0 = time.time()
    for n in sizes:
        for trial in range(NT):
            W = make_linear(regular(n, d, rng), rng)
            vs = rng.sample(range(n), 2); js = rng.sample(range(len(W)), 2)
            rec = dict(d=d, n=n, m=len(W), trial=trial,
                       pres=[excess_core(n, W, {v}) for v in vs],
                       con=[excess_core(n, W, set(W[j]), exclude=(j,)) for j in js], secs=round(time.time() - t0, 1))
            out.write(json.dumps(rec) + '\n'); out.flush(); print(rec, flush=True)
            if time.time() - t0 > 1400: sys.exit(0)
