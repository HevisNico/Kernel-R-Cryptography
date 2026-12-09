"""P-attempt for CHF3: replace every triple T={a,b,c} of H by a gadget on T + z + private ports, hoping
that H' (all gadgets, one global root z) has a SPANNING hypertree (polynomial: Lovasz matroid parity,
lessons of size 2 and 3) iff H has a covering Berge-forest.

Gadget semantics: in a spanning hypertree the gadget's chosen lessons form a forest; every private port
must lie in a component containing a terminal.  The gadget's PATTERN = partition of the terminals
{a,b,c,z} induced by those components (blocks of size >= 2).  The reduction is faithful iff the
realisable pattern set is exactly
    OFF  = {}                 (T unused)
    ON   = {abc}              (T used, not the root of its component)
    ROOT = {abcz}             (T used, root)
Any pattern linking z or a terminal pair without the whole of T lets an uncovered port hang on z.

Parity lemma (pure triples): a component with e triples has 2e+1 ports, so OFF forces an even number
of private ports and ROOT an odd number: no triple-only gadget exists.  We search mixed gadgets.
"""
import itertools, sys

TERM = ['a', 'b', 'c', 'z']
GOOD = {frozenset(), frozenset([frozenset('abc')]), frozenset([frozenset('abcz')])}


def patterns(edges, privs):
    pats = set()
    m = len(edges)
    for r in range(m + 1):
        for sub in itertools.combinations(edges, r):
            parent = {}
            def f(x):
                while parent.setdefault(x, x) != x:
                    parent[x] = parent[parent[x]]; x = parent[x]
                return x
            ok = True
            for j, L in enumerate(sub):
                for v in L:
                    a, b = f(('e', j)), f(v)
                    if a == b:
                        ok = False; break
                    parent[a] = b
                if not ok:
                    break
            if not ok:
                continue
            # every private must be covered and connected to some terminal
            comp = {}
            for v in list(TERM) + privs:
                comp.setdefault(f(v), set()).add(v)
            bad = False
            for C in comp.values():
                ps = [v for v in C if v in privs]
                if ps and not any(v in TERM for v in C):
                    bad = True
            if bad:
                continue
            pat = frozenset(frozenset(v for v in C if v in TERM) for C in comp.values()
                            if len([v for v in C if v in TERM]) >= 2)
            pats.add(pat)
    return pats


def search(npriv, maxedges):
    privs = ['p%d' % i for i in range(npriv)]
    V = TERM + privs
    cand = [frozenset(e) for k in (2, 3) for e in itertools.combinations(V, k)]
    # symmetry: a,b,c play symmetric roles only if the gadget is symmetric; we do not force symmetry
    found = []
    tested = 0
    for r in range(1, maxedges + 1):
        for E in itertools.combinations(cand, r):
            if not all(any(p in e for e in E) for p in privs):
                continue
            tested += 1
            P = patterns(list(E), privs)
            if P == GOOD:
                found.append(E)
                return found, tested
    return found, tested


if __name__ == '__main__':
    for npriv in (0, 1, 2):
        for me in range(1, 6 if npriv < 2 else 5):
            f, tested = search(npriv, me)
            print('privates=%d, <=%d lessons: tested %d gadgets, faithful found: %s' % (npriv, me, tested, f[:1]))
            sys.stdout.flush()
            if f:
                break
