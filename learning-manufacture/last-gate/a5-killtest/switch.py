# [V] Whole-curriculum switch lemma for the group-equation curriculum (latin template), tested with S3.
# Encoding "ours": Var(v,g) = {e(v,j,h): j∋v, h≠g};  Con(j,a) = {c_j, sig(j, a1 a2 a3)} + {e(W(j,r), j, a_r)}.
# Encoding "D":    Var(v,g) = {X_v} + {e(v,j,h): h≠g};  Con(j,a) = {C(j, a1a2a3)} + slots   (no shared c_j).
# Enumerate ALL families of pairwise-disjoint lessons (exhaustively), group by union, list switches,
# and check the lemma: change set S nonempty, every constraint touching S is used in both covers and
# contains >= 2 variables of S.
import sys, itertools, random
sys.path.insert(0, '.')
from groups import Group, S3
G = Group(S3()); q = G.n; M = G.mul
def build(n, W, enc):
    ports = {}
    def P(key):
        if key not in ports: ports[key] = len(ports)
        return 1 << ports[key]
    var_les = {}
    for v in range(n):
        for g in range(q):
            mask = P(('X', v)) if enc == 'D' else 0
            for j, sc in enumerate(W):
                if v in sc:
                    for h in range(q):
                        if h != g: mask |= P(('e', v, j, h))
            var_les[(v, g)] = mask
    con_les = {}
    for j, sc in enumerate(W):
        for a in itertools.product(range(q), repeat=3):
            b = M[M[a[0]][a[1]]][a[2]]
            mask = (P(('c', j)) | P(('s', j, b))) if enc == 'ours' else P(('C', j, b))
            for r in range(3): mask |= P(('e', sc[r], j, a[r]))
            con_les[(j, a)] = mask
    return var_les, con_les
def families(n, W, var_les, con_les, enc):
    # DFS: per variable choose none / one Var; per constraint choose a set of Con(j,.) (ours: <=1; D: any disjoint set)
    out = {}
    m = len(W)
    def rec_con(j, used, fam):
        if j == m:
            out.setdefault(used, []).append(tuple(fam)); return
        rec_con(j + 1, used, fam)
        cands = [(k, L) for k, L in con_les.items() if k[0] == j and not (L & used)]
        if enc == 'ours':
            for k, L in cands:
                fam.append(k); rec_con(j + 1, used | L, fam); fam.pop()
        else:
            def sub(i, used2):
                if i == len(cands): return
                for t in range(i, len(cands)):
                    k, L = cands[t]
                    if not (L & used2):
                        fam.append(k); rec_con(j + 1, used2 | L, fam)
                        sub(t + 1, used2 | L); fam.pop()
            sub(0, used)
    def rec_var(v, used, fam):
        if v == n:
            rec_con(0, used, fam); return
        rec_var(v + 1, used, fam)
        for g in range(q):
            L = var_les[(v, g)]
            if L and not (L & used):
                fam.append(('V', v, g)); rec_var(v + 1, used | L, fam); fam.pop()
    rec_var(0, 0, [])
    return out
def check(n, W, enc, verbose=False):
    var_les, con_les = build(n, W, enc)
    fams = families(n, W, var_les, con_les, enc)
    nsw, bad, sizes = 0, 0, []
    for U, fl in fams.items():
        if len(fl) < 2: continue
        for f1, f2 in itertools.combinations(fl, 2):
            nsw += 1
            V1 = {x[1]: x[2] for x in f1 if x[0] == 'V'}; V2 = {x[1]: x[2] for x in f2 if x[0] == 'V'}
            C1 = {x[0] for x in f1 if x[0] != 'V'}; C2 = {x[0] for x in f2 if x[0] != 'V'}
            S = {v for v in V1 if v in V2 and V1[v] != V2[v]}
            okS = bool(S) and all((j in C1 and j in C2 and len(S & set(W[j])) >= 2) for j in range(len(W)) if S & set(W[j]))
            if not okS: bad += 1
            sizes.append(len(set(f1) ^ set(f2)) // 2)
            if verbose and nsw <= 2: print('   switch', f1, '<->', f2, 'S =', S)
    return len(fams), nsw, bad, (min(sizes) if sizes else None)
cases = [
    ('H1', 3, [(0, 1, 2), (0, 1, 2)]),
    ('H2', 3, [(0, 1, 2), (2, 1, 0)]),
    ('H3', 4, [(0, 1, 2), (1, 2, 3)]),
    ('H4', 4, [(0, 1, 2), (0, 1, 3)]),
    ('H5', 4, [(0, 1, 2), (1, 3, 0)]),
    ('H6', 5, [(0, 1, 2), (2, 3, 4)]),
]
print('encoding "ours" (constraint port c_j in every Con(j,.)), group S3:')
for name, n, W in cases:
    nf, nsw, bad, mn = check(n, W, 'ours')
    print(f'  {name} W={W}: families={nf}, switches={nsw}, violating lemma={bad}, min switch size={mn}')
print('encoding "D" (selector port only, no c_j), group S3, one constraint:')
nf, nsw, bad, mn = check(3, [(0, 1, 2)], 'D', verbose=True)
print(f'  W=[(0,1,2)]: families={nf}, switches={nsw}, (lemma-violating = local switches)={bad}, min switch size={mn}')
