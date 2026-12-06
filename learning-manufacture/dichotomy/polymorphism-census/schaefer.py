"""Polymorphism tests.
Boolean: symmetric relation R_{A,d} = {x in {0,1}^d : sum x in A}. Schaefer classes via closure under
const0, const1, AND, OR, majority, minority.  k=2 (each lesson-variable in exactly 2 port constraints = edge CSP,
symmetric relations = general factor problem): Cornuejols 1988: P iff every allowed set has no gap of length >= 2.
Siggers: SAT search for an idempotent 4-ary s with s(r,a,r,e)=s(a,r,e,a) preserving the given relations
(Kearnes-Markovic-McKenzie: such s exists iff the core language is tractable)."""
import itertools
from pysat.solvers import Cadical153

def rel(A, d):
    return [x for x in itertools.product((0, 1), repeat=d) if sum(x) in A]

OPS = {
    'const0': (1, lambda a: 0), 'const1': (1, lambda a: 1),
    'AND': (2, lambda a, b: a & b), 'OR': (2, lambda a, b: a | b),
    'majority': (3, lambda a, b, c: (a & b) | (a & c) | (b & c)),
    'minority': (3, lambda a, b, c: a ^ b ^ c),
}
CLASS = {'const0': '0-valid', 'const1': '1-valid', 'AND': 'Horn', 'OR': 'dual-Horn',
         'majority': 'bijunctive', 'minority': 'affine'}

def closed(R, op):
    ar, f = OPS[op]
    S = set(R)
    if not R: return True
    for ts in itertools.product(R, repeat=ar):
        y = tuple(f(*col) for col in zip(*ts))
        if y not in S: return False
    return True

def schaefer(lang, consts=()):
    """lang: iterable of (A, d). consts: constants present as unary relations (0 and/or 1).
    Returns list of Schaefer classes the whole language is in."""
    rels = [rel(A, d) for A, d in lang]
    if 0 in consts: rels.append([(0,)])
    if 1 in consts: rels.append([(1,)])
    out = []
    for op in OPS:
        if all(closed(R, op) for R in rels): out.append(CLASS[op])
    return out

def max_gap(A, d):
    s = sorted(A)
    if not s: return 0
    return max([b - a - 1 for a, b in zip(s, s[1:])] + [0])

def siggers(rels, D, idempotent=True):
    """rels: list of relations (lists of tuples over range(D)). Return True/False (exists 4-ary Siggers)."""
    pool = {}
    def v(args, val):
        key = (args, val)
        if key not in pool: pool[key] = len(pool) + 1
        return pool[key]
    s = Cadical153()
    dom = range(D)
    for args in itertools.product(dom, repeat=4):
        lits = [v(args, x) for x in dom]
        s.add_clause(lits)
        for a, b in itertools.combinations(lits, 2): s.add_clause([-a, -b])
    if idempotent:
        for x in dom: s.add_clause([v((x, x, x, x), x)])
    for r_, a, e in itertools.product(dom, repeat=3):
        A1, A2 = (r_, a, r_, e), (a, r_, e, a)
        for x in dom:
            s.add_clause([-v(A1, x), v(A2, x)]); s.add_clause([v(A1, x), -v(A2, x)])
    for R in rels:
        m = len(R[0]); Rs = set(R)
        bad = [u for u in itertools.product(dom, repeat=m) if u not in Rs]
        for ts in itertools.product(R, repeat=4):
            cols = list(zip(*ts))
            for u in bad:
                s.add_clause([-v(tuple(cols[i]), u[i]) for i in range(m)])
    ok = s.solve(); s.delete(); return ok

def boolean_siggers(lang, consts=(), dmax=4):
    rels = [rel(A, d) for A, d in lang if d <= dmax and rel(A, d)]
    if 0 in consts: rels.append([(0,)])
    if 1 in consts: rels.append([(1,)])
    return siggers(rels, 2) if rels else True

if __name__ == '__main__':
    print('1-in-3', schaefer([({1}, 3)]), boolean_siggers([({1}, 3)]))
    print('atleast2of4', schaefer([({2, 3, 4}, 4)]))
    print('exactly2of4', schaefer([({2}, 4)]), boolean_siggers([({2}, 4)]))
    print('parity', schaefer([({0, 2}, 3), ({1, 3}, 3)], (0, 1)), boolean_siggers([({0, 2}, 3), ({1, 3}, 3)], (0, 1)))
    print('mod3 {0,3} of 4', schaefer([({0, 3}, 4)]), boolean_siggers([({0, 3}, 4)]))
