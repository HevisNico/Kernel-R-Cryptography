# Control: GF(3) linear template as a curriculum (dual-rail RHS selectors, no private ports).
# Ports: X v ; C(j,c) for c in GF(3) ; q(j,v,d) for v in scope(j), d in GF(3).
# Var(v,z) = {X v} + {q(j,v,d) : j ∋ v, d != z}
# Con(j,c,a) = {C(j,c)} + {q(j,v,a_v) : v in scope j}   for a with sum coef*a = c (mod 3)
import itertools, random, sys
from collections import Counter

def build(n, m, rng):
    cons = []
    for _ in range(m):
        sc = tuple(rng.sample(range(n), 3)); co = tuple(rng.choice([1,2]) for _ in range(3))
        cons.append((sc, co))
    les = {}
    for v in range(n):
        for z in range(3):
            les[('V',v,z)] = frozenset([('X',v)] + [('q',j,v,d) for j,(sc,co) in enumerate(cons) if v in sc for d in range(3) if d != z])
    for j,(sc,co) in enumerate(cons):
        for a in itertools.product(range(3), repeat=3):
            c = sum(x*y for x,y in zip(co,a)) % 3
            les[('C',j,c,a)] = frozenset([('C',j,c)] + [('q',j,sc[t],a[t]) for t in range(3)])
    return cons, les

def exact_cover_count(s, les, limit=10**6):
    # Algorithm X: count exact covers of s by lessons inside s (lessons are distinct keys)
    inside = [L for L in les.values() if L <= s]
    by_port = {}
    for i,L in enumerate(inside):
        for p in L: by_port.setdefault(p, []).append(i)
    for p in s:
        if p not in by_port: return 0
    cnt = 0
    def rec(uncov, used_ports):
        nonlocal cnt
        if cnt >= limit: return
        if not uncov: cnt += 1; return
        p = min(uncov, key=lambda q: sum(1 for i in by_port[q] if not (inside[i] & used_ports)))
        for i in by_port[p]:
            L = inside[i]
            if L & used_ports: continue
            rec(uncov - L, used_ports | L)
    rec(frozenset(s), frozenset())
    return cnt

def solve_mod3(rows, n):
    # rows: list of (dict var->coef, rhs); return True if consistent
    rows = [(dict(r), b % 3) for r,b in rows]
    piv = {}
    for r,b in rows:
        r = {k:v%3 for k,v in r.items() if v%3}
        # reduce by pivots
        changed = True
        while True:
            ks = [k for k in r if k in piv]
            if not ks: break
            k = ks[0]; pr, pb = piv[k]; f = r[k] * pow(pr[k], -1, 3) % 3
            for kk,vv in pr.items():
                r[kk] = (r.get(kk,0) - f*vv) % 3
                if r[kk] == 0: del r[kk]
            b = (b - f*pb) % 3
        if not r:
            if b: return False
            continue
        k = min(r); piv[k] = (r, b)
    return True

def rule(s, cons, n):
    rows = []
    Xin = {v for v in range(n) if ('X',v) in s}
    fixed = {}
    for j,(sc,co) in enumerate(cons):
        R = [c for c in range(3) if ('C',j,c) in s]
        pres = {v: {d for d in range(3) if ('q',j,v,d) in s} for v in sc}
        if len(R) == 0:
            for v in sc:
                if v in Xin:
                    if len(pres[v]) != 2: return False
                    z = ({0,1,2} - pres[v]).pop()
                    if fixed.get(v, z) != z: return False
                    fixed[v] = z
                elif pres[v]: return False
        elif len(R) == 1:
            row = {}; rhs = R[0]
            for t,v in enumerate(sc):
                if v in Xin:
                    if len(pres[v]) != 3: return False
                    row[v] = (row.get(v,0) + co[t]) % 3
                else:
                    if len(pres[v]) != 1: return False
                    rhs = (rhs - co[t]*next(iter(pres[v]))) % 3
            rows.append((row, rhs))
        else:
            if any(v in Xin for v in sc): return False
            if any(len(pres[v]) != len(R) for v in sc): return False
            # local brute force: assign a^c for c in R, distinct per coordinate covering pres
            sols = {c: [a for a in itertools.product(range(3), repeat=3) if sum(x*y for x,y in zip(co,a))%3==c and all(a[t] in pres[sc[t]] for t in range(3))] for c in R}
            ok = False
            for choice in itertools.product(*[sols[c] for c in R]):
                if all(len({a[t] for a in choice}) == len(R) for t in range(3)): ok = True; break
            if not ok: return False
    for v,z in fixed.items(): rows.append(({v:1}, z))
    # every port of s must be one of the handled kinds; X v of a degree-0 var is fine
    return solve_mod3(rows, n)

def random_packing_union(les, rng, p=0.5):
    keys = list(les); rng.shuffle(keys); U = set()
    for k in keys:
        if rng.random() < p and not (les[k] & U): U |= les[k]
    return frozenset(U)

if __name__ == '__main__':
    rng = random.Random(7)
    agree = Counter()
    for trial in range(60):
        n, m = rng.choice([(5,6),(6,7),(6,8),(7,9)])
        cons, les = build(n, m, rng)
        ports = sorted(set().union(*les.values()))
        states = []
        # dual-rail states
        allq = {p for p in ports if p[0] in ('X','q')}
        for _ in range(6):
            y = [rng.randrange(3) for _ in range(m)]
            states.append(frozenset(allq | {('C',j,y[j]) for j in range(m)}))
        # lived states and one-swap perturbations, and mixtures
        for _ in range(10):
            s = random_packing_union(les, rng, rng.choice([0.2,0.5,0.9]))
            states.append(s)
            if s:
                pin = rng.choice(sorted(s)); pout = rng.choice(ports)
                if pout not in s: states.append(frozenset((s - {pin}) | {pout}))
            s2 = random_packing_union(les, rng, 0.5)
            mix = frozenset(x for x in s | s2 if rng.random() < 0.9)
            states.append(mix)
        for s in states:
            bf = exact_cover_count(s, les, limit=1) > 0
            ru = rule(s, cons, n)
            agree[(bf, ru)] += 1
    print('brute force vs Gauss rule (bf, rule): counts', dict(agree))
    # D-state multiplicity and port degrees
    rng = random.Random(11)
    for (n,m) in ((6,9),(7,11),(8,12)):
        cons, les = build(n, m, rng)
        allq = {p for p in set().union(*les.values()) if p[0] in ('X','q')}
        x = [rng.randrange(3) for _ in range(n)]
        y = [sum(co[t]*x[sc[t]] for t in range(3)) % 3 for sc,co in cons]
        s = frozenset(allq | {('C',j,y[j]) for j in range(m)})
        cnt = exact_cover_count(s, les)
        nsol = sum(1 for xx in itertools.product(range(3), repeat=n) if all(sum(co[t]*xx[sc[t]] for t in range(3))%3 == y[j] for j,(sc,co) in enumerate(cons)))
        inside = [L for L in les.values() if L <= s]
        degs = Counter(sum(1 for L in inside if p in L) for p in s)
        print(f'n={n} m={m}: planted D-state, exact covers={cnt}, solutions of Ax=y: {nsol}; port degree histogram inside s: {dict(sorted(degs.items()))}')
    # local switch through a constraint with two RHS ports
    cons, les = build(5, 4, random.Random(3))
    sc, co = cons[0]; found = None
    for a in itertools.product(range(3), repeat=3):
        for b in itertools.product(range(3), repeat=3):
            ca = sum(x*y for x,y in zip(co,a))%3; cb = sum(x*y for x,y in zip(co,b))%3
            if ca == cb or any(a[t]==b[t] for t in range(3)): continue
            for T in ((0,1),(0,2),(1,2)):
                a2 = tuple(b[t] if t in T else a[t] for t in range(3)); b2 = tuple(a[t] if t in T else b[t] for t in range(3))
                if sum(x*y for x,y in zip(co,a2))%3 == ca:
                    found = ((ca,a),(cb,b),(ca,a2),(cb,b2)); break
            if found: break
        if found: break
    L = lambda c,a: les[('C',0,c,a)]
    M1 = [L(*found[0]), L(*found[1])]; M2 = [L(*found[2]), L(*found[3])]
    print('two-RHS local switch:', found, ' disjoint sides:', not (M1[0]&M1[1]) and not (M2[0]&M2[1]), ' equal unions:', (M1[0]|M1[1]) == (M2[0]|M2[1]))
