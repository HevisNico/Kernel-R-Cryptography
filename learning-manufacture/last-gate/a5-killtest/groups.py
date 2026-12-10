# Small permutation-group helpers: A5 and S3 as tuples
import itertools
def compose(p, q):  # (p*q)(i) = p(q(i))
    return tuple(p[q[i]] for i in range(len(q)))
def inverse(p):
    r = [0]*len(p)
    for i, x in enumerate(p): r[x] = i
    return tuple(r)
def sign(p):
    s, seen = 1, [False]*len(p)
    for i in range(len(p)):
        if not seen[i]:
            j, l = i, 0
            while not seen[j]:
                seen[j] = True; j = p[j]; l += 1
            if l % 2 == 0: s = -s
    return s
def A5():
    return [p for p in itertools.permutations(range(5)) if sign(p) == 1]
def S3():
    return list(itertools.permutations(range(3)))
class Group:
    def __init__(self, elems):
        self.E = elems; self.idx = {e: i for i, e in enumerate(elems)}; self.n = len(elems)
        self.mul = [[self.idx[compose(a, b)] for b in elems] for a in elems]
        self.inv = [self.idx[inverse(a)] for a in elems]
        self.one = self.idx[tuple(range(len(elems[0])))]
