# Round 7 checks at n = 3, 7 (hard case n = 2^m - 1, r = m - 1 NOTs, M = 2^r):
#  (1) SepZ conditions <=> inductive-invariant conditions (random sigma);
#  (2) for random r-NOT circuits C with C(0)=1, C(1)=0: I_C = {|x|+1-C(x)-2 rho_C(x) <= 0} contains 0, excludes 1,
#      and is closed under Z_C-steps (Z_C = {C = parity}), with no correctness assumption;
#  (3) for f agreeing with C on Z_f (but possibly not elsewhere): I_C is a Z_f-invariant; and counterexamples
#      when C disagrees with f on some point of Z_f.
import os
import random, sys, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lex_check import rand_circuit, evaluate
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
pc = lambda x: bin(x).count('1')
def reach(n, Z):
    N = 1 << n; order = sorted(range(N), key=pc); P0 = [False]*N; P2 = [False]*N
    for x in order:
        if Z[x]: P0[x] = (x == 0) or any(P0[x ^ (1 << i)] for i in range(n) if x >> i & 1)
    for x in reversed(order):
        if Z[x]: P2[x] = (x == N-1) or any(P2[x | (1 << i)] for i in range(n) if not x >> i & 1)
    return P0, P2
def is_inv(n, Z, I):
    N = 1 << n
    if not I[0] or I[N-1]: return False
    return all(not (I[x] and Z[x] and Z[x | (1 << i)]) or I[x | (1 << i)] for x in range(N) for i in range(n) if not x >> i & 1)
def is_sepz(n, Z, s, P0, P2):
    N = 1 << n
    if any(P0[x] and not s[x] for x in range(N)) or any(P2[x] and s[x] for x in range(N)): return False
    return all(not (Z[x] and Z[x | (1 << i)]) or s[x] <= s[x | (1 << i)] for x in range(N) for i in range(n) if not x >> i & 1)
st = dict(circ=0, hard=0, closedZC=0, invf_ok=0, invf_tests=0, wrong_tests=0, wrong_fail=0, sep_eq=0, sep_tests=0)
for n in (3, 7):
    m = n.bit_length(); r = m - 1; M = 1 << r; N = 1 << n
    for trial in range(4000 if n == 3 else 1500):
        C = rand_circuit(n, random.randint(6, 40), r); st['circ'] += 1
        ev = [evaluate(C, x, n) for x in range(N)]; g = [e[0] for e in ev]
        if not (g[0] == 1 and g[N-1] == 0): continue
        st['hard'] += 1
        val = [int(''.join(map(str, e[1])), 2) if r else 0 for e in ev]      # first NOT most significant
        rho = [M - 1 - v for v in val]
        par = [1 - pc(x) % 2 for x in range(N)]                               # [|x| even]
        ZC = [g[x] == par[x] for x in range(N)]
        I = [pc(x) + 1 - g[x] - 2*rho[x] <= 0 for x in range(N)]
        assert is_inv(n, ZC, I); st['closedZC'] += 1
        # f agreeing with C on Z_f: take f = g except flip some points OUTSIDE Z_C to parity-violating values
        # (points outside Z_C keep g != par after any change only if f stays != par there): choose f = g on Z_C,
        # arbitrary on complement subject to f != par there (so Z_f = Z_C) -> trivial; instead shrink Z: set f = 1-par
        # on random points of Z_C (removing them from Z_f): then C agrees with f on Z_f.
        f = g[:]
        for x in range(1, N-1):
            if ZC[x] and random.random() < 0.3: f[x] = 1 - par[x]
        Zf = [f[x] == par[x] for x in range(N)]
        assert all(g[x] == f[x] for x in range(N) if Zf[x])
        If = [pc(x) + 1 - g[x] - 2*rho[x] <= 0 for x in range(N)]
        st['invf_tests'] += 1; st['invf_ok'] += is_inv(n, Zf, If)
        # SepZ <=> invariant for f (random sigma, and the extreme ones)
        P0, P2 = reach(n, Zf)
        if not any(P0[x] and P2[x] for x in range(N)):
            for s in ([int(P0[x]) for x in range(N)], [int(not P2[x]) for x in range(N)], [int(v) for v in If],
                      [random.randint(0, 1) for _ in range(N)]):
                st['sep_tests'] += 1; st['sep_eq'] += (is_sepz(n, Zf, s, P0, P2) == is_inv(n, Zf, [bool(v) for v in s]))
        # C wrong somewhere on Z_f: add a point x outside Z_C to Z_f by setting f(x) = par(x) != g(x)
        outside = [x for x in range(1, N-1) if not ZC[x]]
        if outside:
            f2 = g[:]; x0 = random.choice(outside); f2[x0] = par[x0]
            Zf2 = [f2[x] == par[x] for x in range(N)]
            P0b, P2b = reach(n, Zf2)
            if not any(P0b[x] and P2b[x] for x in range(N)):       # f2 still in the hard case (disjoint pair)
                st['wrong_tests'] += 1; st['wrong_fail'] += (not is_inv(n, Zf2, I))
print(st)
