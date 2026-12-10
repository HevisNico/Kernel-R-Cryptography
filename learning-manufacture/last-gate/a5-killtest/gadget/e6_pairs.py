"""E6 [V]: group-specific attack by pair collisions (the m >~ n^{3/2} regime).
A constraint x_u x_v x_w = b gives two exact binary consequences through the pair products
    Q_uv := (x_u x_v)^-1 = x_w b^-1        and        Q_vw := (x_v x_w)^-1 = b^-1 x_u .
Two constraints sharing an ordered consecutive pair (u,v) therefore give a bijection x_a = L x_b R between their third
variables. We run union-find with labels x_node = P x_root Q over variables + pair nodes; each cycle gives
x^-1 A x = B on the root (A, B conjugate is necessary: a deterministic check), and each root keeps the set
S_r of values it can take. Empty S_r = refutation (sound: only exact consequences are used).
Reports, per (n, m): collisions, independent cycles, refutation rate on random b, planted: never refuted (sanity)
and fraction of variables whose value is determined."""
import sys, random, json, time
sys.path.insert(0, '.')
from a5lib import G, MUL, INV, ONE, phi, regular
import numpy as np

M = [[int(MUL[a, b]) for b in range(G)] for a in range(G)]
I = [int(INV[a]) for a in range(G)]
FULL = (1 << G) - 1

def conj_set(A, B):
    s = 0
    for x in range(G):
        if M[M[I[x]][A]][x] == B: s |= 1 << x
    return s

def pull(P, Q, S):
    s = 0
    for y in range(G):
        if S >> M[M[P][y]][Q] & 1: s |= 1 << y
    return s

def attack(n, W, b):
    par, PP, QQ, S, size = {}, {}, {}, {}, {}
    def node(k):
        if k not in par: par[k] = k; PP[k] = ONE; QQ[k] = ONE; S[k] = FULL; size[k] = 1
        return k
    def find(v):
        path = []
        while par[v] != v: path.append(v); v = par[v]
        r = v
        # recompute labels from the top of the path down
        for u in reversed(path):
            p = par[u]
            if p != r:
                PP[u] = M[PP[u]][PP[p]]; QQ[u] = M[QQ[p]][QQ[u]]; par[u] = r
        return r
    cycles = 0; refuted = False; pairs = {}
    def union(a, bnode, L, R):
        nonlocal cycles, refuted
        ra = find(a); rb = find(bnode)
        Pa, Qa = (PP[a], QQ[a]) if a != ra else (ONE, ONE)
        Pb, Qb = (PP[bnode], QQ[bnode]) if bnode != rb else (ONE, ONE)
        # x_a = L x_b R  ->  Pa x_ra Qa = L Pb x_rb Qb R
        if ra == rb:
            cycles += 1
            A = M[I[M[L][Pb]]][Pa]; B = M[M[Qb][R]][I[Qa]]
            S[ra] &= conj_set(A, B)
            if S[ra] == 0: refuted = True
            return
        if size[ra] <= size[rb]:   # x_ra = (Pa^-1 L Pb) x_rb (Qb R Qa^-1)
            P = M[M[I[Pa]][L]][Pb]; Q = M[M[Qb][R]][I[Qa]]
            par[ra] = rb; PP[ra] = P; QQ[ra] = Q; size[rb] += size[ra]
            S[rb] &= pull(P, Q, S[ra])
            if S[rb] == 0: refuted = True
        else:                      # x_rb = (L Pb)^-1 Pa x_ra Qa (Qb R)^-1
            P = M[I[M[L][Pb]]][Pa]; Q = M[Qa][I[M[Qb][R]]]
            par[rb] = ra; PP[rb] = P; QQ[rb] = Q; size[ra] += size[rb]
            S[ra] &= pull(P, Q, S[rb])
            if S[ra] == 0: refuted = True
    for v in range(n): node(('x', v))
    for j, (u, v, w) in enumerate(W):
        bj = b[j]; bi = I[bj]
        for key, other, L, R in ((('q', u, v), ('x', w), ONE, bi), (('q', v, w), ('x', u), bi, ONE)):
            pairs[key] = pairs.get(key, 0) + 1
            node(key); union(key, other, L, R)
            if refuted: break
        if refuted: break
    coll = sum(c - 1 for c in pairs.values() if c > 1)
    det = 0
    if not refuted:
        for v in range(n):
            r = find(('x', v))
            if bin(S[r]).count('1') == 1: det += 1
    return dict(refuted=refuted, cycles=cycles, collisions=coll, determined=det / n)

if __name__ == '__main__':
    rng = random.Random(6)
    sizes = [int(a) for a in sys.argv[1].split(',')]
    NT = int(sys.argv[2]) if len(sys.argv) > 2 else 5
    out = open('logs/e6_pairs.jsonl', 'w')
    for n in sizes:
        regimes = [('d=4 regular', None)] + [(f'c={c}', c) for c in (0.1, 0.4, 0.8, 1.6, 3.2)]
        for name, c in regimes:
            acc = []
            for t in range(NT):
                if c is None: W = regular(n, 4, rng)
                else:
                    m = int(c * n ** 1.5); W = []
                    while len(W) < m:
                        e = tuple(rng.sample(range(n), 3)); W.append(e)
                x = [rng.randrange(G) for _ in range(n)]
                bp = phi(W, x); br = [rng.randrange(G) for _ in W]
                t0 = time.time(); rp = attack(n, W, bp); rr = attack(n, W, br)
                rec = dict(n=n, regime=name, m=len(W), trial=t, planted=rp, random=rr, secs=round(time.time() - t0, 1))
                out.write(json.dumps(rec) + '\n'); out.flush(); acc.append(rec)
            refr = sum(r['random']['refuted'] for r in acc); refp = sum(r['planted']['refuted'] for r in acc)
            print(f"n={n} {name:12s} m={acc[0]['m']:6d} collisions(planted) {np.mean([r['planted']['collisions'] for r in acc]):8.1f} "
                  f"cycles {np.mean([r['planted']['cycles'] for r in acc]):8.1f} | random refuted {refr}/{NT} | planted refuted {refp}/{NT} "
                  f"determined {np.mean([r['planted']['determined'] for r in acc]):.3f}", flush=True)
