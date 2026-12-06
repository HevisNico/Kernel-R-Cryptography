"""Measure CaDiCaL cost of recovering a valid history (writer set + verified lived order) on random curricula.
Curriculum always published SORTED (lexicographic); lived order never visible.
Usage: python measure.py OUT.jsonl rule_indices(comma|all) [budget] [tlim] [reps]"""
import sys, json, time, random, itertools
from threading import Timer
from multiprocessing import Pool
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from rules import make_rules, instance, constraints, find_order

_CNT = itertools.count()
NS = [60, 90, 120, 150, 180, 240]
DS = [9, 12]

def dfa_clauses(lits, mod, allowed_res, pool):
    """sum(lits) mod `mod` in allowed_res, via one-hot state chain."""
    cl = []
    u = next(_CNT)
    st = [pool.id(('s0', u, v)) for v in range(mod)]
    cl.append([st[0]]); cl += [[-st[v]] for v in range(1, mod)]
    for i, x in enumerate(lits):
        nx = [pool.id(('s', u, i, v)) for v in range(mod)]
        for v in range(mod):
            cl.append([-st[v], x, nx[v]])                # x=0 keep
            cl.append([-st[v], -x, nx[(v + 1) % mod]])   # x=1 advance
        for a, b in itertools.combinations(nx, 2): cl.append([-a, -b])
        st = nx
    cl.append([st[v] for v in range(mod) if v in allowed_res])
    return cl

def encode(n, L, A, inc, fixed, r):
    pool = IDPool(start_from=len(L) + 1); cl = []
    x = lambda j: j + 1
    for j, v in fixed.items(): cl.append([x(j)] if v else [-x(j)])
    for p in range(n):
        un = [j for j in inc[p] if j not in fixed]
        if not un: continue
        f1 = sum(fixed[j] for j in inc[p] if j in fixed)
        res = sorted(a - f1 for a in A[p] if 0 <= a - f1 <= len(un))
        d = len(un); lits = [x(j) for j in un]
        if len(res) == d + 1: continue
        if not res: cl.append([]); continue
        if len(res) == 1:
            if res[0] == 0: cl += [[-l] for l in lits]
            elif res[0] == d: cl += [[l] for l in lits]
            elif res[0] == 1:
                cl.append(lits); cl += [[-a, -b] for a, b in itertools.combinations(lits, 2)]
            else: cl += CardEnc.equals(lits, res[0], vpool=pool, encoding=EncType.seqcounter).clauses
        elif res == list(range(res[0], d + 1)):
            cl += CardEnc.atleast(lits, res[0], vpool=pool, encoding=EncType.seqcounter).clauses if res[0] > 1 else [lits]
        elif res == list(range(0, res[-1] + 1)):
            cl += CardEnc.atmost(lits, res[-1], vpool=pool, encoding=EncType.seqcounter).clauses
        else:
            gaps = {b - a for a, b in zip(res, res[1:])}
            mod = 2 if gaps == {2} else 3 if gaps == {3} else None
            if mod and (res[0] + mod > d or True) and set(range(res[0] % mod, d + 1, mod)) == set(res):
                cl += dfa_clauses(lits, mod, {res[0] % mod}, pool)
            else:   # generic: DFA over exact counts
                cl += dfa_clauses(lits, d + 1, set(res), pool)
    return cl

def run_solver(cl, budget, deadline, assumptions=()):
    s = Cadical153(bootstrap_with=cl)
    s.conf_budget(budget)
    tl = max(0.01, deadline - time.time())
    tm = Timer(tl, lambda: s.interrupt()); tm.start()
    r = s.solve_limited(expect_interrupt=True); tm.cancel()
    c = s.accum_stats().get('conflicts', 0)
    model = s.get_model() if r else None
    s.delete(); return r, c, model

def method(r):
    if r['fam'] == 'free' or not r['guard'] or r['t'] == 1: return 'count'
    if r['mode'] == 'allnone' and r['C'] == 1: return 'count'
    if r['t'] >= r['k'] * r['C']: return 'count'
    return 'order'

def job(args):
    ri, D, n, rep, budget, tlim = args
    r = make_rules()[ri]
    if method(r) == 'order': return job_order(r, ri, D, n, rep, budget, tlim)
    seed = 7919 * ri + 104729 * D + 1009 * n + rep
    rng = random.Random(seed)
    c = D / r['k']
    L, g, S0 = instance(r, n, c, rng)
    t0 = time.time()
    inc, A, fixed = constraints(r, n, L, g)
    cl = encode(n, L, A, inc, fixed, r)
    nfixed = len(fixed); unfixed = len(L) - nfixed
    tot = 0; rounds = 0; verified = False; status = 'unsolved'; collapse_fail = 0
    deadline = t0 + tlim
    while True:
        rr, cc, model = run_solver(cl, max(1, budget - tot), deadline)
        tot += cc; rounds += 1
        if rr is None: status = 'budget'; break
        if rr is False: status = 'UNSAT'; break
        S = [j for j in range(len(L)) if model[j] > 0]
        if find_order(r, n, L, g, S, rng):
            verified = True; status = 'ok'; break
        collapse_fail += 1
        cl.append([-(j + 1) if model[j] > 0 else (j + 1) for j in range(len(L)) if j not in fixed])
        if rounds >= 25 or time.time() > deadline: status = 'collapse?'; break
    return dict(ri=ri, rule=r['name'], D=D, n=n, rep=rep, k=r['k'], m=len(L), W=sum(1 for v in g if v), unfixed=unfixed,
                conflicts=tot, time=round(time.time() - t0, 3), status=status, verified=verified, rounds=rounds,
                collapse_fail=collapse_fail, method='count')

def job_order(r, ri, D, n, rep, budget, tlim):
    import ordersolve
    seed = 7919 * ri + 104729 * D + 1009 * n + rep
    rng = random.Random(seed)
    L, g, S0 = instance(r, n, D / r['k'], rng)
    o = ordersolve.solve(r, n, L, g, budget, tlim)
    status = 'ok' if (o['res'] and o['verified']) else ('UNSAT' if o['res'] is False else ('budget' if o['res'] is None else 'unverified'))
    row = dict(ri=ri, rule=r['name'], D=D, n=n, rep=rep, k=r['k'], m=len(L), W=sum(1 for v in g if v), unfixed=o['unfixed'],
               conflicts=o['conflicts'], time=o['time'], status=status, verified=bool(o['verified']), rounds=o['rounds'],
               method='order')
    # collapse probe (small n): is the first count-CSP solution realisable by some lived order? (exact check)
    if n <= 90:
        inc, A, fixed = constraints(r, n, L, g)
        cl = encode(n, L, A, inc, fixed, r)
        tried = 0; real = 0
        for _ in range(5):
            rr, cc, model = run_solver(cl, 100000, time.time() + 10)
            if not rr: break
            S = [j for j in range(len(L)) if model[j] > 0]
            q = ordersolve.solve(r, n, L, g, 100000, 20, fixS=S)
            tried += 1; real += bool(q['res'])
            cl.append([-(j + 1) if model[j] > 0 else (j + 1) for j in range(len(L)) if j not in fixed])
        row['collapse_probe'] = [real, tried]
    return row

if __name__ == '__main__':
    out = sys.argv[1]
    R = make_rules()
    idx = list(range(len(R))) if sys.argv[2] == 'all' else [int(i) for i in sys.argv[2].split(',')]
    budget = int(sys.argv[3]) if len(sys.argv) > 3 else 200000
    tlim = float(sys.argv[4]) if len(sys.argv) > 4 else 30
    reps = int(sys.argv[5]) if len(sys.argv) > 5 else 5
    pool = Pool(3)
    f = open(out, 'a')
    # series = (rule, D); escalate n; stop series after the first n with >= 3/5 censored
    series = [(ri, D) for ri in idx for D in DS]
    active = {s: True for s in series}
    for n in NS:
        jobs = [(ri, D, n, rep, budget, tlim) for (ri, D) in series if active[(ri, D)] for rep in range(reps)]
        if not jobs: break
        res = pool.map(job, jobs, chunksize=1)
        cnt = {}
        for row in res:
            f.write(json.dumps(row) + '\n')
            key = (row['ri'], row['D'])
            cnt[key] = cnt.get(key, 0) + (row['status'] != 'ok')
        f.flush()
        for key, v in cnt.items():
            if v >= (reps + 1) // 2: active[key] = False
        print(f'n={n} done, {len(jobs)} jobs, active series {sum(active.values())}', flush=True)
