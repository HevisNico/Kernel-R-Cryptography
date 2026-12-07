"""MAJ5 o XOR_r predicate, planted instances, GF(2) degree-d expansion."""
import numpy as np, random, itertools

def maj5(bits):
    return 1 if sum(bits) >= 3 else 0

def pred_r(xvals, r=3):
    # xvals: length 5r, blocks of r consecutive -> parity -> MAJ5
    z = [ (sum(xvals[t*r:(t+1)*r]) & 1) for t in range(5) ]
    return maj5(z)

def gen_instance(n, m, r=3, seed=0):
    rng = random.Random(seed)
    x = np.array([rng.randint(0,1) for _ in range(n)], dtype=np.uint8)
    scopes = [ tuple(rng.sample(range(n), 5*r)) for _ in range(m) ]
    y = np.array([ pred_r([int(x[i]) for i in S], r) for S in scopes ], dtype=np.uint8)
    return x, scopes, y

# ---- quadratic approximation data: which x-monomials appear ----
def quad_terms(scope, r=3):
    """Return (linear_vars, quad_pairs) for Q = 1 + e1 + e2 in x for one scope.
    e1 = sum of all 5r scope vars (linear).
    e2 = sum_{s<t} z_s z_t ; z_s z_t = (sum block s)(sum block t) -> cross-block products.
    (within-block squares vanish: z^2=z already counted in e1-ish; e2 is cross only)."""
    blocks = [ scope[t*r:(t+1)*r] for t in range(5) ]
    lin = list(scope)  # all 5r vars (e1)
    pairs = []
    for s in range(5):
        for t in range(s+1,5):
            for a in blocks[s]:
                for b in blocks[t]:
                    pairs.append((min(a,b),max(a,b)))
    return lin, pairs

def eval_quad(xvals_full, scope, r=3):
    """Evaluate 1+e1+e2 over GF2 given full x vector (np array)."""
    lin, pairs = quad_terms(scope, r)
    v = 1
    for i in lin: v ^= int(xvals_full[i])
    for (a,b) in pairs: v ^= (int(xvals_full[a]) & int(xvals_full[b]))
    return v & 1

# ---- GF(2) rank via bit-packed rows (python ints) ----
def gf2_rank(rows_as_int):
    basis = []
    for r in rows_as_int:
        cur = r
        for b in basis:
            cur = min(cur, cur ^ b)
        if cur:
            basis.append(cur)
            basis.sort(reverse=True)
    return len(basis)

def gf2_rank_fast(rows):
    """rows: list of python ints (bitmask). Returns rank. Pivot-based."""
    piv = {}
    rank = 0
    for r in rows:
        cur = r
        while cur:
            hb = cur.bit_length()-1
            if hb in piv:
                cur ^= piv[hb]
            else:
                piv[hb] = cur
                rank += 1
                break
    return rank
