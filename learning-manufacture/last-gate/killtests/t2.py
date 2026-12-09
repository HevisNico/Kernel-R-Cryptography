# Task 2: Lemma 5' numerically. Triples (S, IN, OUT): is there a packing P with IN <= P, P & OUT = {}, S <= U(P)?
# Compatibility levels: C0 literal (IN disjoint, IN&OUT empty, every p in S has a lesson not in OUT);
# C1 available (every p in S \ U(IN) has a lesson not in OUT and disjoint from U(IN));
# C2 = C1 + unit propagation on the natural CNF under the assumptions gives no conflict.
import sys, random, time, json
from multiprocessing import Pool
from common import *
from t1 import make
from pysat.solvers import Solver
class Tri:
    def __init__(self, n, C):
        self.n, self.C, self.m = n, C, len(C); self.inc = incidence(n, C)
        self.sel = [self.m + 1 + v for v in range(n)]; cls = []
        for v in range(n):
            lits = [j + 1 for j in self.inc[v]]
            for a, b in itertools.combinations(lits, 2): cls.append([-a, -b])
            cls.append([-self.sel[v]] + lits)
        self.s = Solver(name='cadical153', bootstrap_with=cls); self.up = Solver(name='minisat22', bootstrap_with=cls)
    def assum(self, S, IN, OUT): return [self.sel[v] for v in S] + [j + 1 for j in IN] + [-(j + 1) for j in OUT]
    def coverable(self, S, IN, OUT):
        if not self.s.solve(assumptions=self.assum(S, IN, OUT)): return None
        mod = self.s.get_model(); return [j for j in range(self.m) if mod[j] > 0]
    def compat(self, S, IN, OUT, level):
        IN, OUT = set(IN), set(OUT)
        if IN & OUT: return False
        u = set()
        for j in IN:
            if u & set(self.C[j]): return False
            u |= set(self.C[j])
        for p in S:
            if level == 0:
                if not any(j not in OUT for j in self.inc[p]): return False
            elif p not in u:
                if not any(j not in OUT and not (set(self.C[j]) & u) for j in self.inc[p]): return False
        if level >= 2:
            ok, _ = self.up.propagate(assumptions=self.assum(S, IN, OUT))
            if not ok: return False
        return True
def rand_packing(T, k, rng):
    order = list(range(T.m)); rng.shuffle(order); P, u = [], set()
    for j in order:
        if len(P) >= k: break
        if not (set(T.C[j]) & u): P.append(j); u |= set(T.C[j])
    return P
def random_test(T, rng, ntri=200, level=1):
    n = T.n; res = []; lastok = 0
    for k in range(1, n // 3 + 1):
        cov = tot = rej = 0
        while tot < ntri and rej < 20 * ntri:
            S = rng.sample(range(n), k); IN = rand_packing(T, k, rng)
            OUT = rng.sample([j for j in range(T.m) if j not in IN], k)
            if not T.compat(S, IN, OUT, level): rej += 1; continue
            tot += 1; cov += T.coverable(S, IN, OUT) is not None
        res.append((k, cov, tot, rej))
        if tot and cov == tot and lastok == k - 1: lastok = k
        if tot == 0 or cov < 0.5 * tot: break
    return lastok, res
def shrink(T, S, IN, OUT, rng):
    items = [('S', x) for x in S] + [('I', x) for x in IN] + [('O', x) for x in OUT]; rng.shuffle(items); i = 0
    def split(it): return [x for t, x in it if t == 'S'], [x for t, x in it if t == 'I'], [x for t, x in it if t == 'O']
    while i < len(items):
        T2 = items[:i] + items[i + 1:]
        if T.coverable(*split(T2)) is None: items = T2
        else: i += 1
    return split(items)
def adversarial(T, rng, level, start=None, pS=0.4, pO=0.4):
    """Hole-chasing growth: each step adds an element that kills the current witness packing, keeping compat level."""
    S, IN, OUT = (list(start[0]), list(start[1]), list(start[2])) if start else ([], [], [])
    for step in range(4 * T.n):
        P = T.coverable(S, IN, OUT)
        if P is None: return shrink(T, S, IN, OUT, rng)
        u = set(v for j in P for v in T.C[j]); Pset = set(P)
        cands = []
        holes = [v for v in range(T.n) if v not in u and v not in S]
        cands += [('S', v) for v in holes]
        # P-lessons covering S-ports (not in IN): force them out
        cands += [('O', j) for j in P if j not in IN and set(T.C[j]) & set(S)]
        # a lesson outside P meeting P-lessons that cover S-ports: force it in (must be disjoint from IN)
        uin = set(v for j in IN for v in T.C[j])
        cands += [('I', j) for j in range(T.m) if j not in Pset and j not in OUT and not (set(T.C[j]) & uin) and set(T.C[j]) & u]
        if not cands: cands = [('S', v) for v in range(T.n) if v not in S]
        rng.shuffle(cands)
        w = {'S': pS, 'O': pO, 'I': 1 - pS - pO}
        cands.sort(key=lambda c: -w[c[0]] * rng.random())
        for t, x in cands[:30]:
            S2, IN2, OUT2 = S + ([x] if t == 'S' else []), IN + ([x] if t == 'I' else []), OUT + ([x] if t == 'O' else [])
            if T.compat(S2, IN2, OUT2, level): S, IN, OUT = S2, IN2, OUT2; break
        else:
            return None
    return None
def local_C0(T):
    """Explicit C0 counterexample: S={p}, IN={K} (K not containing p, meeting max # of p's lessons), OUT = the rest."""
    best = None
    for p in range(T.n):
        Lp = T.inc[p]
        for K in range(T.m):
            if p in T.C[K]: continue
            blocked = [j for j in Lp if set(T.C[j]) & set(T.C[K])]
            if not blocked: continue
            OUT = [j for j in Lp if j not in blocked]
            if T.compat([p], [K], OUT, 0) and T.coverable([p], [K], OUT) is None:
                sz = 2 + len(OUT)
                if best is None or sz < best[0]: best = (sz, p, K, OUT)
    return best
def job(arg):
    n, d, fam, seed, nrand, nadv = arg; rng = random.Random(seed * 7 + n)
    for s2 in range(50):
        C, _ = make(n, d, fam, seed + 1000 * s2); T = Tri(n, C)
        if T.coverable(list(range(n)), [], []) is None: break
    rec = dict(n=n, d=d, fam=fam, seed=seed, girth=berge_girth(n, C, 3)); t0 = time.time()
    rec['local_C0'] = local_C0(T)
    rec['rand_k1'], rec['rand_detail'] = random_test(T, rng, nrand, 1)
    for level in (0, 1, 2):
        best = None; sizes = []
        p = rng.randrange(n); start = ([v for j in T.inc[p] for v in T.C[j] if v != p], [], list(T.inc[p]))
        for r in range(nadv):
            mix = [(0.4, 0.4), (0.8, 0.1), (0.1, 0.8), (0.3, 0.3)][r % 4]
            st = start if r % 5 == 4 else None
            out = adversarial(T, rng, level, st, *mix)
            if out is None: continue
            S, IN, OUT = out; tot = len(S) + len(IN) + len(OUT); sizes.append(tot)
            if best is None or tot < best[0]: best = (tot, len(S), len(IN), len(OUT))
        rec[f'adv_C{level}'] = best; rec[f'adv_C{level}_sizes'] = sorted(sizes)
    rec['time'] = round(time.time() - t0, 1)
    return rec
if __name__ == '__main__':
    ns = [int(x) for x in sys.argv[1].split(',')]; ds = [int(x) for x in sys.argv[2].split(',')]
    fams = sys.argv[3].split(','); K = int(sys.argv[4]); nrand = int(sys.argv[5]); nadv = int(sys.argv[6]); outf = sys.argv[7]
    np_ = int(sys.argv[8]) if len(sys.argv) > 8 else 4
    args = [(n, d, fam, s, nrand, nadv) for n in ns for d in ds for fam in fams for s in range(K)]
    with Pool(np_) as p, open(outf, 'a') as f:
        for rec in p.imap_unordered(job, args):
            f.write(json.dumps(rec) + '\n'); f.flush()
            print(rec['n'], rec['d'], rec['fam'], rec['seed'], 'g', rec['girth'], 'localC0', rec['local_C0'] and rec['local_C0'][0],
                  'randk1', rec['rand_k1'], 'adv', rec['adv_C0'], rec['adv_C1'], rec['adv_C2'], rec['time'], 's', flush=True)
