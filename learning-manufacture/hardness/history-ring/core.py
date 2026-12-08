"""Point-core reduction (upper bound on the ring PC degree). Dropping the axioms of some points keeps the ring
(the conflict complex) and weakens the formula, so D(F) <= D(F_core). Edges meeting no kept point occur in no
axiom; x_e -> 0 maps a refutation onto the subring without e and the subring embeds, so they can be deleted.
Greedy: drop points (random order, several restarts) while 'cover the kept points exactly, other points at most once'
stays UNSAT. usage: core.py instance_seed_args... (same as gen.py forge) out"""
import sys, random
from gen import forge, write_ec

def cover_exists(E, req):
    req = frozenset(req); E = [frozenset(e) for e in E if frozenset(e) & req]
    inc = {v: [e for e in E if v in e] for v in req}
    def rec(left, used):
        if not left: return True
        best = None
        for v in left:
            c = [e for e in inc[v] if not (e & used)]
            if best is None or len(c) < len(best[1]):
                best = (v, c)
                if len(c) <= 1: break
        v, c = best
        for e in c:
            if rec(left - e, used | e): return True
        return False
    return rec(req, frozenset())

def core(E, W, rng, restarts=3):
    best = None
    for r in range(restarts):
        P = list(W); order = P[:]; rng.shuffle(order)
        for v in order:
            Q = [u for u in P if u != v]
            if not cover_exists(E, Q): P = Q
        if best is None or len(P) < len(best): best = P
    return sorted(best)

if __name__ == '__main__':
    n, c, t, seed = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]); out = sys.argv[5]
    E, W = forge(n, c, t, random.Random(seed))
    P = core(E, W, random.Random(seed))
    Ec = [e for e in E if set(e) & set(P)]
    write_ec(out, Ec, P, 'core of forge n=%d t=%d seed=%d m=%d E=%d -> core points=%d edges=%d' % (n, t, seed, len(W), len(E), len(P), len(Ec)))
    print(open(out + '.info').read().strip())
