"""Effective (average-case) language: after rule-forced unaries + full unit propagation of the count-CSP CNF,
which residual port relations survive on unfixed lesson variables?  'hard port' = residual relation outside every
Schaefer class with arity >= 3 (here: exactly-j with 1<=j<=d-1, or a non-interval set) for k>=3; for k=2 a gap >=2.
Reports per rule (D=12, n=120, 3 reps): fraction of lessons unfixed, fraction of ports hard."""
import random, json, statistics as st
from pysat.solvers import Cadical153
from rules import make_rules, instance, constraints
from measure import encode

def hard_rel(res, d, k):
    s = sorted(res)
    if len(s) == d + 1 or d == 0: return False
    if k == 2: return any(b - a >= 3 for a, b in zip(s, s[1:]))
    if d <= 2: return False
    if s == list(range(s[0], d + 1)) or s == list(range(0, s[-1] + 1)): return False  # dual-Horn / Horn
    if all(b - a == 2 for a, b in zip(s, s[1:])) and set(range(s[0] % 2, d + 1, 2)) == set(s): return False  # affine
    if s == [0] or s == [d]: return False
    return True

def analyse(r, n=120, D=12, reps=3):
    fr_un = []; fr_hard = []
    for rep in range(reps):
        rng = random.Random(555 + rep)
        L, g, S = instance(r, n, D / r['k'], rng)
        inc, A, fixed = constraints(r, n, L, g)
        cl = encode(n, L, A, inc, fixed, r)
        s = Cadical153(bootstrap_with=cl); ok, lits = s.propagate(); s.delete()
        fx = dict(fixed)
        for l in lits or []:
            if abs(l) <= len(L): fx[abs(l) - 1] = int(l > 0)
        hard = 0; ports = 0
        for p in range(n):
            un = [j for j in inc[p] if j not in fx]
            if not inc[p]: continue
            ports += 1
            f1 = sum(fx[j] for j in inc[p] if j in fx)
            res = {a - f1 for a in A[p] if 0 <= a - f1 <= len(un)}
            hard += hard_rel(res, len(un), r['k'])
        fr_un.append((len(L) - len(fx)) / len(L)); fr_hard.append(hard / max(1, ports))
    return st.median(fr_un), st.median(fr_hard)

if __name__ == '__main__':
    out = {}
    for i, r in enumerate(make_rules()):
        u, h = analyse(r)
        out[r['name']] = dict(unfixed=round(u, 3), hardports=round(h, 3))
        print(r['name'], out[r['name']], flush=True)
    json.dump(out, open('core.json', 'w'), indent=0)
