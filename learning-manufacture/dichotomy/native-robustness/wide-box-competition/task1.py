"""Task 1: exhaustive commutation check for designs A and B (previous study), on the discrete state that the
designs realise per device.
 * learning cell: dose counts k_i in {0,1} (a dosed port never receives another dose: every lesson containing it fires);
   fire(k,S) = (|S| >= 2) or (S = {i} and k_i = 1)   [design table, box-constant with margin >= 1/8000]
 * AND cell (2 non-learning ports, C = w): fires iff both inputs fire.  Fabrication can give C_j(theta) > g0_j(theta):
   then a silent run with port j pulsed writes ONE capped dose ('creep' flag c_j, cap reached in one dose since
   d_min > ln((1+eps)/(1-eps))).  Creep never changes an AND outcome (margins use w(1+eps)).
Network: two learning cells L1, L2 (A: 1 port each, B: 3 ports each) -> one AND cell.  A lesson is any non-empty set of
source lines (A: 2 lines; B: 6 lines, each learning cell sees the subset of its 3 lines).  Pairs (x,y) of lessons are
tested at every reachable state: step(step(s,x),y) == step(step(s,y),x)?"""
import itertools
def lcell_step(k, S):
    if not S: return k, False
    if len(S) >= 2 or k[S[0]] == 1: return k, True
    k = list(k); k[S[0]] = 1; return tuple(k), False
def single(n):
    subsets = [S for m in range(1, n+1) for S in itertools.combinations(range(n), m)]
    k0 = tuple([0]*n); seen = {k0}; st = [k0]; bad = []
    while st:
        k = st.pop()
        for S in subsets:
            k2, _ = lcell_step(k, S)
            if k2 not in seen: seen.add(k2); st.append(k2)
    for k in seen:
        for x, y in itertools.combinations(subsets, 2):
            if lcell_step(lcell_step(k, x)[0], y)[0] != lcell_step(lcell_step(k, y)[0], x)[0]: bad.append((k, x, y))
    return len(seen), len(subsets), bad
def net(n, creep):
    lines = [(c, p) for c in range(2) for p in range(n)]
    lessons = [L for m in range(1, len(lines)+1) for L in itertools.combinations(lines, m)]
    def step(s, L):
        k1, k2, c = s; ks = [k1, k2]; fired = []
        for ci in range(2):
            S = tuple(p for (cc, p) in L if cc == ci)
            ks[ci], f = lcell_step(ks[ci], S); fired.append(f)
        c = list(c)
        if creep and not all(fired):
            for j in range(2):
                if fired[j]: c[j] = 1         # AND silent with input j pulsed alone: one capped creep dose
        return (ks[0], ks[1], tuple(c))
    s0 = (tuple([0]*n), tuple([0]*n), (0, 0)); seen = {s0}; st = [s0]
    while st:
        s = st.pop()
        for L in lessons:
            s2 = step(s, L)
            if s2 not in seen: seen.add(s2); st.append(s2)
    bad = []
    for s in seen:
        for x, y in itertools.combinations(lessons, 2):
            if step(step(s, x), y) != step(step(s, y), x): bad.append((s, x, y))
    return len(seen), len(lessons), bad
if __name__ == "__main__":
    for name, n in (('A', 1), ('B', 3)):
        ns, nl, bad = single(n)
        print(f"design {name}, single learning cell: {ns} reachable states, {nl} lessons, non-commuting (state, pair): {len(bad)}")
        for creep in (False, True):
            ns, nl, bad = net(n, creep)
            print(f"design {name}, 2 learning cells -> AND, AND creep {'possible (C_j > g0_j on this device)' if creep else 'impossible'}: "
                  f"{ns} reachable states, {nl} lessons, non-commuting (state, pair): {len(bad)}")
            for b in bad[:4]: print("    e.g. state", b[0], " lessons", b[1], b[2])
            if bad:
                # do any of them differ in the learning-cell counts (the observable state)?
                print(f"    pairs whose learning-cell counts differ: 0 by construction (learning cells see only their own lines); "
                      f"all {len(bad)} differ only in the AND creep flags")
