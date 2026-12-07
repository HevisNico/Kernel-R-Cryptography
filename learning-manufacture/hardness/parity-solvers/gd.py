"""Guess-and-determine linearisation attack.
Each output j: x_{S0}^x_{S1}^x_{S2}^(x_{S3}&x_{S4}) = y_j.  If a guessed set G contains S3 or S4,
then for every assignment to G the constraint becomes LINEAR in the remaining variables
(v=0 -> AND=0, v=1 -> AND=other var).  Choose G (greedy max-coverage of the 'AND graph'
with edges {S3,S4}) until #linearised equations >= (n-|G|) + SLACK, then for each of the 2^|G|
guesses Gaussian-eliminate; if consistent, enumerate the affine solution space and check the
remaining (nonlinear) constraints.  Refutes iff no guess survives.  Cost 2^|G| * poly(n)."""
import sys, time, random, json
from gen import gen

def choose_G(n, S, slack):
    edges = [(s[3], s[4]) for s in S]
    inc = [[] for _ in range(n)]
    for j, (u, w) in enumerate(edges): inc[u].append(j); inc[w].append(j)
    covered = [False] * len(S); G = []; ncov = 0; inG = [False] * n
    while ncov < n - len(G) + slack:
        best = max((v for v in range(n) if not inG[v]), key=lambda v: sum(not covered[j] for j in inc[v]))
        G.append(best); inG[best] = True
        for j in inc[best]:
            if not covered[j]: covered[j] = True; ncov += 1
    return G

def alpha_estimate(n, delta, seed, slack=0):
    S, y = gen(n, delta, seed)
    return len(choose_G(n, S, slack)) / n

def eliminate(rows, nv):
    """rows: list of int bitmasks; bit nv = rhs. returns (consistent, pivots dict col->row) """
    piv = {}
    for r in rows:
        for c, pr in piv.items():
            if (r >> c) & 1: r ^= pr
        low = r & ((1 << nv) - 1)
        if low == 0:
            if r: return False, None
            continue
        c = low.bit_length() - 1
        for c2 in list(piv):
            if (piv[c2] >> c) & 1: piv[c2] ^= r
        piv[c] = r
    return True, piv

def attack(n, delta, seed, slack=4):
    S, y = gen(n, delta, seed)
    G = choose_G(n, S, slack); g = len(G); inG = set(G)
    free = [v for v in range(n) if v not in inG]; col = {v: i for i, v in enumerate(free)}; nv = len(free)
    lin = [j for j, s in enumerate(S) if s[3] in inG or s[4] in inG]
    rest = [j for j in range(len(S)) if j not in set(lin)]
    survivors = 0; t = time.time()
    for mask in range(1 << g):
        val = {v: (mask >> i) & 1 for i, v in enumerate(G)}
        rows = []
        for j in lin:
            s = S[j]; r = 0; rhs = y[j]
            terms = [s[0], s[1], s[2]]
            u, w = s[3], s[4]
            if u in inG and w in inG: rhs ^= val[u] & val[w]
            elif u in inG:
                if val[u]: terms.append(w)
            else:
                if val[w]: terms.append(u)
            for v in terms:
                if v in inG: rhs ^= val[v]
                else: r ^= 1 << col[v]
            rows.append(r | (rhs << nv))
        ok, piv = eliminate(rows, nv)
        if not ok: continue
        # consistent: enumerate solution space (small w.h.p.) and check nonlinear rest
        freecols = [c for c in range(nv) if c not in piv]
        if len(freecols) > 20: survivors += 1; continue
        for fm in range(1 << len(freecols)):
            x = dict(val)
            fv = {c: (fm >> i) & 1 for i, c in enumerate(freecols)}
            for c in range(nv):
                if c in fv: x[free[c]] = fv[c]
                else:
                    r = piv[c]; b = (r >> nv) & 1
                    for c2 in freecols:
                        if (r >> c2) & 1: b ^= fv[c2]
                    x[free[c]] = b
            if all((x[s[0]] ^ x[s[1]] ^ x[s[2]] ^ (x[s[3]] & x[s[4]])) == y[j] for j, s in enumerate(S)):
                survivors += 1; break
    return dict(n=n, delta=delta, seed=seed, g=g, alpha=g / n, time=time.time() - t,
                answer='SAT' if survivors else 'UNSAT')

if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'alpha':
        for delta in (1.5, 2, 3):
            for n in (1000, 4000, 16000):
                a = [alpha_estimate(n, delta, s) for s in range(3)]
                print(json.dumps(dict(delta=delta, n=n, alpha=sum(a) / 3)), flush=True)
    else:
        for delta in (1.5, 2, 3):
            for n in (40, 60, 80, 100):
                for s in range(5):
                    print(json.dumps(attack(n, delta, s)), flush=True)
