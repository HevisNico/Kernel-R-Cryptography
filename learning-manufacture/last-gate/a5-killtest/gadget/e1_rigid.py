"""E1 [V]: rigidity and presence on the input cube D, CSP level (passes <-> solutions, step 0 + the lemma in README.md).
For H random 3-uniform d-regular (simple), planted x, b = phi(x):
  * uniqueness of the planted past (SAT with x != x*; Glucose4 conflict budget);
  * if not unique: Hamming distance of the second solution;
  * presence certificate of a typical lesson Var(v, x*_v): deletion-minimal set J of constraints whose subsystem forces
    x_v = x*_v (each removal accepted only if UNSAT is proved within budget, so J is always a valid certificate);
  * absence certificate of a natural absent lesson Var(v, g'), g' != x*_v, fully inside the state: deletion-minimal J
    whose subsystem forbids x_v = g';
  * absence certificate of an absent Con lesson Con(j, a), a != x*|_j, product b_j (fully inside the state).
Selector-guarded clauses + assumptions (incremental)."""
import sys, random, json, time
sys.path.insert(0, '.')
from a5lib import *
from pysat.solvers import Glucose4
from pysat.card import CardEnc, EncType

def build(n, W, b):
    var = lambda v, g: v * G + g + 1
    top = n * G
    cls = []
    for v in range(n):
        lits = [var(v, g) for g in range(G)]; cls.append(lits)
        enc = CardEnc.atmost(lits, bound=1, top_id=top, encoding=EncType.seqcounter); cls += enc.clauses; top = max(top, enc.nv)
    sel = []
    for j, w in enumerate(W):
        top += 1; s = top; sel.append(s)
        for pos in range(3):
            o = [q for q in range(3) if q != pos]
            for a in range(G):
                for c in range(G):
                    z = solve3(pos, (a, c), b[j])
                    cls.append([-s, -var(w[o[0]], a), -var(w[o[1]], c), var(w[pos], z)])
    return cls, sel, var

def min_cert(S, sel, extra, m, rng, budget):
    """deletion-minimal J (list of constraint ids) such that assumptions sel[J] + extra are UNSAT."""
    J = list(range(m)); order = rng.sample(J, m); unknown = 0
    S.conf_budget(budget * 5)
    r0 = S.solve_limited(assumptions=[sel[k] for k in J] + extra)
    if r0 is not False: return None, ('sat' if r0 else 'budget')
    for j in order:
        trial = [k for k in J if k != j]
        S.conf_budget(budget)
        r = S.solve_limited(assumptions=[sel[k] for k in trial] + extra)
        if r is False: J = trial
        elif r is None: unknown += 1
    return J, unknown

if __name__ == '__main__':
    d = int(sys.argv[1]); sizes = [int(v) for v in sys.argv[2].split(',')]; NT = int(sys.argv[3])
    budget = int(sys.argv[4]) if len(sys.argv) > 4 else 200000
    rng = random.Random(1000 + d)
    out = open('logs/e1_rigid_d%d.jsonl' % d, 'a'); t0 = time.time()
    for n in sizes:
        for trial in range(NT):
            W = regular(n, d, rng); m = len(W)
            x = [rng.randrange(G) for _ in range(n)]; b = phi(W, x)
            cls, sel, var = build(n, W, b)
            S = Glucose4(bootstrap_with=cls)
            rec = dict(d=d, n=n, m=m, trial=trial)
            # uniqueness
            S.add_clause([-var(v, x[v]) for v in range(n)])   # NB: permanent; certificates below use the planted x
            S.conf_budget(budget * 5); ts = time.time()
            r = S.solve_limited(assumptions=sel)
            rec['unique'] = (r is False) if r is not None else None
            rec['t_unique'] = round(time.time() - ts, 2)
            if r is True:
                mdl = set(l for l in S.get_model() if l > 0)
                x2 = [next(g for g in range(G) if var(v, g) in mdl) for v in range(n)]
                rec['dist2'] = sum(1 for v in range(n) if x2[v] != x[v])
            S.delete()
            S = Glucose4(bootstrap_with=cls)
            pres, absv, absc = [], [], []
            for rep in range(int(sys.argv[5]) if len(sys.argv) > 5 else 2):
                v = rng.randrange(n)
                # presence of Var(v, x_v): forbid x_v = x*_v
                J, unk = min_cert(S, sel, [-var(v, x[v])], m, rng, budget)
                pres.append((None if J is None else len(J), unk))
                g2 = (x[v] + 1 + rng.randrange(G - 1)) % G
                J, unk = min_cert(S, sel, [var(v, g2)], m, rng, budget)
                absv.append((None if J is None else len(J), unk))
                j = rng.randrange(m); w = W[j]
                while True:
                    a0, a1 = rng.randrange(G), rng.randrange(G)
                    a2 = solve3(2, (a0, a1), b[j])
                    if (a0, a1, a2) != tuple(x[t] for t in w): break
                J, unk = min_cert(S, sel, [var(w[0], a0), var(w[1], a1), var(w[2], a2)], m, rng, budget)
                absc.append((None if J is None else len(J), unk))
            S.delete()
            rec.update(pres=pres, abs_var=absv, abs_con=absc, secs=round(time.time() - t0))
            out.write(json.dumps(rec) + '\n'); out.flush(); print(rec, flush=True)
            if time.time() - t0 > 1500: sys.exit(0)
