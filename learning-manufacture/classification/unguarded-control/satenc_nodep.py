"""Copy of bsf-comparison/satenc.py with depression disabled (dn_t := false). Otherwise unchanged."""
"""SAT encoding of the inverse problem: find per-epoch permutations reproducing Jf."""
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
import numpy as np, time


def encode(inst):
    N, P, E = inst.N, inst.P, inst.epochs
    T = P * E
    pool = IDPool()
    cl = []
    x = {}  # x[mu,t]
    for t in range(T):
        for mu in range(P):
            x[mu, t] = pool.id(('x', mu, t))
    # permutation constraints per epoch
    for e in range(E):
        ts = range(e * P, (e + 1) * P)
        for t in ts:
            cl += CardEnc.equals([x[mu, t] for mu in range(P)], 1, vpool=pool, encoding=EncType.seqcounter).clauses
        for mu in range(P):
            cl += CardEnc.equals([x[mu, t] for t in ts], 1, vpool=pool, encoding=EncType.seqcounter).clauses
    # state vars
    J = {}
    for t in range(T + 1):
        for i in range(N):
            J[i, t] = pool.id(('J', i, t))
    for i in range(N):
        cl.append([J[i, 0] if inst.J0[i] else -J[i, 0]])
        cl.append([J[i, T] if inst.Jf[i] else -J[i, T]])
    cover = [[mu for mu in range(P) if inst.X[mu, i]] for i in range(N)]
    Kc = max(inst.K1 + 1, inst.K0)
    for t in range(T):
        # a[i,t] <-> OR_{mu covers i} x[mu,t]  (exactly one mu per step)
        a = {}
        for i in range(N):
            if not cover[i]:
                continue
            v = pool.id(('a', i, t)); a[i] = v
            lits = [x[mu, t] for mu in cover[i]]
            cl.append([-v] + lits)
            for l in lits:
                cl.append([v, -l])
        # s = sigma_t
        s = pool.id(('s', t))
        ones = [x[mu, t] for mu in range(P) if inst.sigma[mu] == 1]
        zeros = [x[mu, t] for mu in range(P) if inst.sigma[mu] == 0]
        for l in ones: cl.append([s, -l])
        for l in zeros: cl.append([-s, -l])
        # y_i = a_i & J_i ; sequential counter with full equivalence c[j] <-> sum>=j
        idx = sorted(a)
        prev = [None] * (Kc + 1)  # prev[j] literal for "count>=j" so far (None=false)
        for i in idx:
            y = pool.id(('y', i, t))
            cl += [[-y, a[i]], [-y, J[i, t]], [y, -a[i], -J[i, t]]]
            cur = [None] * (Kc + 1)
            for j in range(1, Kc + 1):
                # cur_j <-> prev_j or (prev_{j-1} and y), prev_0 = True
                c = pool.id(('c', i, t, j)); cur[j] = c
                pj = prev[j]
                pjm = True if j == 1 else prev[j - 1]
                # c -> pj or (pjm and y)
                if pjm is None:
                    # c <-> pj
                    if pj is None: cl.append([-c])
                    else: cl += [[-c, pj], [c, -pj]]
                    continue
                if pj is not None:
                    cl.append([c, -pj])
                if pjm is True:
                    cl.append([c, -y])
                    cl.append([-c, y] + ([pj] if pj is not None else []))
                else:
                    cl.append([c, -pjm, -y])
                    cl.append([-c, pjm] + ([pj] if pj is not None else []))
                    cl.append([-c, y] + ([pj] if pj is not None else []))
            prev = cur
        def ge(j):  # literal for h>=j, or bool
            if j <= 0: return True
            if j > Kc or prev[j] is None: return False
            return prev[j]
        # up <-> s & not(h>=K1+1) ; dn <-> not s & h>=K0
        up = pool.id(('up', t)); dn = pool.id(('dn', t))
        g1 = ge(inst.K1 + 1)
        if g1 is True: cl.append([-up])
        elif g1 is False: cl += [[-up, s], [up, -s]]
        else: cl += [[-up, s], [-up, -g1], [up, -s, g1]]
        cl.append([-dn])  # q- = 0: depression disabled (only change vs satenc.py)
        # update
        for i in range(N):
            jn, jo = J[i, t + 1], J[i, t]
            if i not in a or inst.R[t, i] == 0:
                cl += [[-jn, jo], [jn, -jo]]
                continue
            ai = a[i]
            # write1 = ai & up ; write0 = ai & dn ; else hold
            cl += [[jn, -ai, -up], [-jn, -ai, -dn],
                   [-jn, jo, ai], [jn, -jo, ai],
                   [-jn, jo, up], [jn, -jo, dn]]
            # if ai & ~up & ~dn hold: covered by last two (jo ->jn unless dn; jn->jo unless up)
    return cl, x, pool


def solve(inst, solver='cadical195', budget=None):
    t0 = time.time()
    cl, x, pool = encode(inst)
    tenc = time.time() - t0
    with Solver(name=solver, bootstrap_with=cl) as s:
        if budget:
            s.conf_budget(budget)
            r = s.solve_limited()
        else:
            r = s.solve()
        st = s.accum_stats()
        model = s.get_model() if r else None
    seq = None
    if model:
        ms = set(l for l in model if l > 0)
        T = inst.P * inst.epochs
        seq = [next(mu for mu in range(inst.P) if x[mu, t] in ms) for t in range(T)]
    return dict(res=r, conflicts=st.get('conflicts', -1), decisions=st.get('decisions', -1),
                time=time.time() - t0, tenc=tenc, nvars=pool.top, ncl=len(cl), seq=seq)
