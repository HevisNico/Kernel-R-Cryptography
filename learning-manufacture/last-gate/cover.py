# Coverage oracle: is a port set S contained in some packing union of C?  (SAT, incremental, assumptions)
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
class Cover:
    def __init__(self, n, C, name='cadical153'):
        self.n, self.C = n, C; self.m = len(C)
        self.inc = [[] for _ in range(n)]
        for j, t in enumerate(C):
            for v in t: self.inc[v].append(j + 1)          # lesson var j+1
        self.sel = [self.m + 1 + v for v in range(n)]        # selector: port v must be covered
        self.s = Solver(name=name)
        top = self.m + n
        for v in range(n):
            amo = CardEnc.atmost(lits=self.inc[v], bound=1, top_id=top, encoding=EncType.pairwise)
            for cl in amo.clauses: self.s.add_clause(cl)
            self.s.add_clause([-self.sel[v]] + self.inc[v])
    def coverable(self, S):
        ok = self.s.solve(assumptions=[self.sel[v] for v in S])
        if not ok: return None
        mod = self.s.get_model(); return [j for j in range(self.m) if mod[j] > 0]
    def union(self, P):
        u = set()
        for j in P: u |= set(self.C[j])
        return u
    def maximal(self, P, rng=None):
        u = self.union(P); P = list(P); order = list(range(self.m))
        if rng: rng.shuffle(order)
        for j in order:
            if not (set(self.C[j]) & u): P.append(j); u |= set(self.C[j])
        return P, u
