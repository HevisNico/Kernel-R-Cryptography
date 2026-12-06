"""Non-Boolean writer domains (dose levels / multiplicities in {0,1,2}): port relations of arity 2..3 (and 4 when
cheap), Siggers search (idempotent: all constants added, as the forced/zero-port unaries realise them) and named
polymorphisms."""
import itertools, json
from schaefer import siggers

D = 3
def R_sum(g, d): return [x for x in itertools.product(range(D), repeat=d) if sum(x) == g]
def R_clip2(g, d): return [x for x in itertools.product(range(D), repeat=d) if min(2, sum(x)) == g]
def R_max(g, d): return [x for x in itertools.product(range(D), repeat=d) if max(x) == g]
def R_min_top(g, d): return [x for x in itertools.product(range(D), repeat=d) if min(x) == g]
def R_mod3(g, d): return [x for x in itertools.product(range(D), repeat=d) if sum(x) % 3 == g]
def R_guard_level(g, d):   # guarded t=1 with dose levels: writers disjoint; port shows level of its unique writer
    if g == 0: return [tuple([0] * d)]
    return [x for x in itertools.product(range(D), repeat=d) if sorted(x) == [0] * (d - 1) + [g]]
def R_sum_gate(g, d):      # graded dose, guard t=1 ("first writer only") is R_guard_level; free graded sum is R_sum
    return R_sum(g, d)

RULES = {
    'NB1 multiplicity/graded dose, exact sum (free gate)': (R_sum, range(0, 5)),
    'NB2 graded dose, clipped at C=2 (free gate)': (R_clip2, range(0, 3)),
    'NB3 level write = max(current, level)': (R_max, range(0, 3)),
    'NB4 level write = min (erasure-to-level)': (R_min_top, range(0, 3)),
    'NB5 cyclic counter: sum mod 3': (R_mod3, range(0, 3)),
    'NB6 guarded t=1 with dose levels {1,2}': (R_guard_level, range(0, 3)),
}

def poly_named(rels):
    ops = {
        'max': lambda a, b: max(a, b), 'min': lambda a, b: min(a, b),
        'median': lambda a, b, c: sorted((a, b, c))[1],
        'x-y+z mod3': lambda a, b, c: (a - b + c) % 3,
        '2x+2y mod3 (=-(x+y))': lambda a, b: (2 * a + 2 * b) % 3,
    }
    out = []
    for nm, f in ops.items():
        ar = f.__code__.co_argcount; good = True
        for R in rels:
            S = set(R)
            for ts in itertools.product(R, repeat=ar):
                if tuple(f(*c) for c in zip(*ts)) not in S: good = False; break
            if not good: break
        if good: out.append(nm)
    return out

if __name__ == '__main__':
    res = {}
    for nm, (f, gs) in RULES.items():
        rels = [f(g, d) for d in (2, 3) for g in gs if f(g, d)]
        consts = [[(v,)] for v in range(D)]
        sig_id = siggers(rels + consts, D, idempotent=True)
        sig_noid = siggers(rels, D, idempotent=False)
        named = poly_named(rels + consts)
        res[nm] = dict(siggers_idempotent=sig_id, siggers_any=sig_noid, named=named)
        print(nm, '| Siggers(idempotent, with constants):', sig_id, '| Siggers(no constants):', sig_noid, '| named:', named, flush=True)
    json.dump(res, open('nonbool.json', 'w'), indent=1)
