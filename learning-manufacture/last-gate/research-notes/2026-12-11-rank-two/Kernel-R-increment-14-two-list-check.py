"""Finite tests of binary list rounding on ordered 3-uniform, 4-regular hosts.
Only the Python standard library is needed. The tests do not establish the
asymptotic uniform kernel bound or construct the input lists from public data.
"""
from collections import Counter
from itertools import permutations, product
from random import Random

# Boolean vectors on a triple are stored as three-bit integers.
def affine_hull(R):
    p = min(R)
    H = {0}
    for r in R:
        H |= {x ^ r ^ p for x in H}
    return H, {x ^ p for x in H}

EVEN = {x for x in range(8) if x.bit_count() % 2 == 0}
DIAGONAL = {0, 7}

def check_local(R):
    assert R
    assert all((a ^ b).bit_count() != 1 for a in R for b in R)
    H, A = affine_hull(R)
    assert H <= EVEN or H <= DIAGONAL
    assert all(e not in H for e in (1, 2, 4))
    return H, A

G = [p for p in permutations(range(5))
     if sum(p[i] > p[j] for i in range(5) for j in range(i+1, 5)) % 2 == 0]
index = {p: i for i, p in enumerate(G)}
e = index[tuple(range(5))]
M = [[index[tuple(a[b[i]] for i in range(5))] for b in G] for a in G]
g = index[(1, 2, 0, 3, 4)]  # order three
assert e == 0 and M[M[g][g]][g] == e

def local_relation(lists, y):
    return {r for r in range(8)
            if M[M[lists[0][r & 1]][lists[1][(r >> 1) & 1]]][lists[2][(r >> 2) & 1]] == y}

def host(n, rng):
    assert n % 3 == 0
    while True:
        slots = list(range(n)) * 4
        rng.shuffle(slots)
        H = [tuple(slots[i:i+3]) for i in range(0, len(slots), 3)]
        if all(len(set(j)) == 3 for j in H) and len({tuple(sorted(j)) for j in H}) == len(H):
            return H

def image(H, z):
    return [M[M[z[a]][z[b]]][z[c]] for a, b, c in H]

def solve_affine(n, rows):
    """Rows (mask,rhs), exact binary Gauss; return all affine data or None."""
    pivots = {}
    for mask, rhs in rows:
        while mask:
            p = mask.bit_length() - 1
            if p not in pivots:
                pivots[p] = mask, rhs
                break
            row, val = pivots[p]
            mask ^= row
            rhs ^= val
        else:
            if rhs:
                return None
    free = [j for j in range(n) if j not in pivots]
    def complete(x, homogeneous):
        for p in sorted(pivots):
            mask, rhs = pivots[p]
            if ((mask & x).bit_count() & 1) != (0 if homogeneous else rhs):
                x ^= 1 << p
        return x
    return complete(0, False), [complete(1 << j, True) for j in free]

def solve_lists(H, Y, lists):
    n = len(lists)
    rows = []
    nonaffine = 0
    for (a,b,c), y in zip(H,Y):
        R = local_relation((lists[a],lists[b],lists[c]), y)
        if not R:
            return [], None, nonaffine
        D, A = check_local(R)
        nonaffine += len(A) != len(R)
        p = min(R)
        for k in range(1,8):
            if all((k & x).bit_count() % 2 == 0 for x in D):
                row = sum(1 << v for i,v in enumerate((a,b,c)) if (k >> i) & 1)
                rows.append((row, (k & p).bit_count() & 1))
    solution = solve_affine(n, rows)
    if solution is None:
        return [], None, nonaffine
    x0, basis = solution
    X = [x0]
    for b in basis:
        X += [x ^ b for x in X]
    found = []
    for x in X:
        z = tuple(L[(x >> i) & 1] for i,L in enumerate(lists))
        if image(H,z) == Y:
            found.append(z)
    return sorted(found), len(basis), nonaffine

def brute(H,Y,lists):
    return sorted(z for z in product(*lists) if image(H,z) == Y)

if __name__ == '__main__':
    counts = Counter()
    for mask in range(1,256):
        R = {i for i in range(8) if (mask >> i) & 1}
        if all((a ^ b).bit_count() != 1 for a in R for b in R):
            D,A = check_local(R)
            counts[(len(R), len(A))] += 1
    print('All nonempty independent sets of the Boolean cube, (relation size,hull size):', sorted(counts.items()))
    counts = Counter()
    for a,b,c in product(range(1,60),repeat=3):
        R = local_relation(((e,a),(e,b),(e,c)),e)
        D,A = check_local(R)
        counts[(len(R),len(A))] += 1
    assert sum(counts.values()) == 59**3
    print('All normalized A5 binary-list triples:', sum(counts.values()), sorted(counts.items()))
    rng = Random(1412)
    rank_counts = Counter(); na = 0
    for n in (6,9,12):
        for _ in range(15):
            H = host(n,rng)
            for kind in ('random-planted','cyclic-planted','cyclic-all-e','random-target'):
                if kind.startswith('cyclic'):
                    lists = [(e,g)]*n
                    W = tuple(e if kind=='cyclic-all-e' else rng.choice((e,g)) for _ in range(n))
                else:
                    lists = [tuple(rng.sample(range(60),2)) for _ in range(n)]
                    W = tuple(rng.choice(L) for L in lists)
                Y = image(H,W) if kind != 'random-target' else [rng.randrange(60) for _ in H]
                Z,d,k = solve_lists(H,Y,lists)
                assert Z == brute(H,Y,lists)
                rank_counts[d] += 1; na += k
    print('180 small-host cases: exact agreement with brute force; hull nullities:', dict(rank_counts), 'nonaffine local relations:',na)
    rank_counts = Counter(); na = 0; sizes = Counter()
    for n in (30,60,120,300):
        for _ in range(10):
            H=host(n,rng)
            for kind in ('random-planted','cyclic-planted','cyclic-all-e'):
                if kind.startswith('cyclic'):
                    lists = [(e,g)]*n
                    W = tuple(e if kind=='cyclic-all-e' else rng.choice((e,g)) for _ in range(n))
                else:
                    lists = [tuple(rng.sample(range(60),2)) for _ in range(n)]
                    W = tuple(rng.choice(L) for L in lists)
                Y=image(H,W)
                Z,d,k=solve_lists(H,Y,lists)
                assert W in Z
                rank_counts[d]+=1; na+=k; sizes[len(Z)]+=1
    print('120 larger planted cases: supplied-list decoder recovers a witness in all; hull nullities:',dict(rank_counts),'witness counts:',dict(sizes),'nonaffine local relations:',na)
    # Three-letter one-hot hull: a+b+c=0 in C3, b,c in {0,1}.
    triples=[((-b-c)%3,b,c) for b,c in product((0,1),repeat=2)]
    s=0
    for a,b,c in triples:
        s ^= (1<<a) | (1<<(3+b)) | (1<<(5+c))
    assert s == 3  # e_0 + e_1 in the first block, zero elsewhere
    print('Three-letter one-hot counterexample verified:',triples,'xor=',s)
