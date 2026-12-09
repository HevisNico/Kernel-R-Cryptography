# Brute-force checks for round-1 claims (small n).
import random, itertools, sys
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)

def pc(x): return bin(x).count('1')

def analyze(n, f):
    N = 1<<n; full = N-1
    w = [pc(x) for x in range(N)]
    order = sorted(range(N), key=lambda x: w[x])
    # d_x: max decreases on chain 0->x (ending at x)
    d = [0]*N
    for x in order:
        best = 0
        for i in range(n):
            if x>>i & 1:
                y = x ^ (1<<i)
                best = max(best, d[y] + (1 if (f[y]==1 and f[x]==0) else 0))
        d[x] = best
    # u_x: max decreases on chain starting at x
    u = [0]*N
    for x in reversed(order):
        best = 0
        for i in range(n):
            if not (x>>i & 1):
                y = x | (1<<i)
                best = max(best, u[y] + (1 if (f[x]==1 and f[y]==0) else 0))
        u[x] = best
    return w, d, u, order

def admissible(n, f, rho, M):
    N = 1<<n
    for x in range(N):
        if not (0 <= rho[x] <= M-1): return False
        for i in range(n):
            if not (x>>i & 1):
                y = x | (1<<i)
                if rho[y] < rho[x]: return False
                if f[x]==1 and f[y]==0 and rho[y] <= rho[x]: return False
    return True

def reach(n, Z, order):
    N = 1<<n
    P0 = [False]*N; P2 = [False]*N
    for x in order:
        if not Z[x]: continue
        if x == 0: P0[x] = True; continue
        P0[x] = any(P0[x ^ (1<<i)] for i in range(n) if x>>i & 1)
    for x in reversed(order):
        if not Z[x]: continue
        if x == N-1: P2[x] = True; continue
        P2[x] = any(P2[x | (1<<i)] for i in range(n) if not (x>>i & 1))
    return P0, P2

def rand_hard_f(n):
    # f = [|x| even] xor phi, phi blocks all maximal chains, phi(0)=phi(1)=0
    N = 1<<n
    # random up-set g via random threshold-ish
    while True:
        wts = [random.random() for _ in range(n)]
        th = random.uniform(0.3, 0.7)*sum(wts)
        g = [sum(wts[i] for i in range(n) if x>>i & 1) >= th for x in range(N)]
        if not g[0] and g[N-1]: break
    phi = [0]*N
    for x in range(N):
        if g[x] and any(not g[x ^ (1<<i)] for i in range(n) if x>>i & 1):
            phi[x] = 1
    for x in range(N):
        if random.random() < 0.15: phi[x] ^= 1
    phi[0] = 0; phi[N-1] = 0
    f = [((pc(x)+1) % 2) ^ phi[x] for x in range(N)]
    return f

def check_hard(n, trials):
    m = n.bit_length(); assert n == (1<<m)-1
    r = m-1; M = 1<<r; N = 1<<n
    stats = dict(tried=0, valid=0)
    for _ in range(trials):
        f = rand_hard_f(n)
        assert f[0]==1 and f[N-1]==0
        w, d, u, order = analyze(n, f)
        dmax = max(d)
        Z = [f[x] == ((w[x]+1) % 2) for x in range(N)]
        P0, P2 = reach(n, Z, order)
        disjoint = not any(P0[x] and P2[x] for x in range(N))
        stats['tried'] += 1
        # (a) d(f) <= M-1  <=>  P0, P2 disjoint
        assert (dmax <= M-1) == disjoint, (dmax, disjoint)
        if not disjoint: continue
        stats['valid'] += 1
        phi = [0 if Z[x] else 1 for x in range(N)]
        # (b) sigma = 1_{P0} gives admissible rho via ell
        ell = [ (0 if P0[x] else 2) if Z[x] else 1 for x in range(N)]
        rho = [(w[x]+1-f[x]-ell[x])//2 for x in range(N)]
        assert all((w[x]+1-f[x]-ell[x]) % 2 == 0 for x in range(N))
        assert admissible(n, f, rho, M)
        # also sigma = 1 - 1_{P2}
        ell2 = [ (2 if P2[x] else 0) if Z[x] else 1 for x in range(N)]
        rho2 = [(w[x]+1-f[x]-ell2[x])//2 for x in range(N)]
        assert admissible(n, f, rho2, M)
        # (c) Kardes R = max(j-1, d) admissible; ell_R <=0 on P0, >=2 on P2
        j = [(w[x]+1-f[x])//2 for x in range(N)]
        R = [max(j[x]-1, d[x]) for x in range(N)]
        assert admissible(n, f, R, M)
        # (d) every admissible rank: test d_x and M-1-u_x and random mixes
        cands = [d, [M-1-u[x] for x in range(N)], R, rho, rho2]
        for rh in cands:
            assert admissible(n, f, rh, M)
            L = [w[x]+1-f[x]-2*rh[x] for x in range(N)]
            assert all(L[x] <= 0 for x in range(N) if P0[x])
            assert all(L[x] >= 2 for x in range(N) if P2[x])
        # (e) waste inequality on random subcubes
        W = n + 2 + f[0] - f[N-1] - 2*M
        assert W == 2
        for _ in range(50):
            a = random.randrange(N); b = random.randrange(N)
            al, be = a & b, a | b
            q = pc(be) - pc(al)
            KQ = M - d[al] - u[be]
            assert 2*KQ >= q + 1 - W, (KQ, q)
    return stats

def check_propC(n, trials):
    # easy cases: f(0)=0 or f(1)=1 (n=2^m-1), or n+1 not power of 2
    m = (n+1).bit_length() - (1 if (n+1) & n == 0 else 0)  # Fisch(n)
    Fn = (n).bit_length() if True else None
    fisch = 0
    while (1<<fisch) < n+1: fisch += 1
    r = fisch - 1; M = 1<<r; N = 1<<n
    ok = 0
    for _ in range(trials):
        # random f with d(f) <= M-1 (needed anyway)
        f = [random.randint(0,1) for _ in range(N)]
        w, d, u, order = analyze(n, f)
        if max(d) > M-1: continue
        if (n == 2*M-1) and f[0]==1 and f[N-1]==0: continue
        if f[N-1]==1 or n <= 2*M-2:
            rho = [(w[x]+1-f[x])//2 for x in range(N)]
        else:  # f[0]==0
            rho = [(w[x]-f[x])//2 for x in range(N)]
        assert admissible(n, f, rho, M), (n, f[0], f[N-1])
        ok += 1
    return ok

if __name__ == '__main__':
    for n in (3, 7):
        print('hard', n, check_hard(n, 300 if n==7 else 2000))
    for n in (3,4,5,6,7):
        print('propC', n, check_propC(n, 3000))
