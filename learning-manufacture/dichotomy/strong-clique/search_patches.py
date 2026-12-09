# Item 3 (open): search for symmetric "patch" systems that would turn the one-port gadget
# H + {{v,u} : u in U} (FIXED-PORT, coNP-hard) into a whole-curriculum reduction.
# Wanted: K = H + pairs + Pi is predictable iff H has no exact cover of U, for all test instances H.
# Pi ranges over families invariant under Sym(U) x Sym(Z) (types = (#U-ports, #Z-ports)), |Z| <= 5,
# and over families invariant under Sym(U) only for |Z| <= 2; lessons have <= 3 ports, v in no Pi-lesson.
# Run: python3 -I search_patches.py
import itertools, random
random.seed(7)

def unpredictable(K):
    # some port missable: a packing avoiding x that meets every lesson through x (bitmasks)
    ports = 0
    for L in K: ports |= L
    for x in range(ports.bit_length()):
        b = 1 << x
        if not ports & b: continue
        withx = [L for L in K if L & b]
        avoid = [L for L in K if not L & b]
        if b in K: continue
        def rec(i, used):
            if all(L & used for L in withx): return True
            if i == len(avoid): return False
            if not avoid[i] & used and rec(i + 1, used | avoid[i]): return True
            return rec(i + 1, used)
        if rec(0, 0): return True
    return False

def has_cover(H, U):
    def rec(rem):
        if not rem: return True
        x = rem & -rem
        return any(rec(rem & ~T) for T in H if T & x and T & rem == T)
    return rec(U)

q = 2; nU = 3 * q; Ubits = list(range(nU)); v = nU
def mask(s): return sum(1 << i for i in s)
inst = {True: [], False: []}
while len(inst[True]) < 6 or len(inst[False]) < 10:
    H = list({mask(random.sample(Ubits, 3)) for _ in range(random.randint(2, 6))})
    c = has_cover(H, mask(Ubits))
    if len(inst[c]) < (6 if c else 10): inst[c].append(H)

def pi_from_types(Z, types):
    out = set()
    for (k, s) in types:
        for A in itertools.combinations(Ubits, k):
            for S in itertools.combinations(Z, s):
                if k + s >= 1: out.add(mask(A + S))
    return list(out)

def test(Pi):
    for c in (False, True):
        for H in inst[c]:
            K = H + [(1 << v) | (1 << u) for u in Ubits] + Pi
            if unpredictable(K) != c: return False
    return True

found = []; tried = 0
for nz in range(0, 6):
    Z = list(range(nU + 1, nU + 1 + nz))
    alltypes = [(k, s) for k in range(0, 3) for s in range(0, min(3 - k, nz) + 1) if k + s >= 1]
    for r in range(len(alltypes) + 1):
        for types in itertools.combinations(alltypes, r):
            tried += 1
            if test(pi_from_types(Z, types)): found.append((nz, types))
# Sym(U) only, |Z| <= 2: types (k, specific Z-subset)
for nz in (1, 2):
    Z = list(range(nU + 1, nU + 1 + nz))
    subs = [S for s in range(0, nz + 1) for S in itertools.combinations(Z, s)]
    alltypes = [(k, S) for k in range(0, 3) for S in subs if 1 <= k + len(S) <= 3]
    for r in range(len(alltypes) + 1):
        for types in itertools.combinations(alltypes, r):
            tried += 1
            Pi = list({mask(A + S) for (k, S) in types for A in itertools.combinations(Ubits, k)})
            if test(Pi): found.append((nz, types))
print("patch families tried: %d; families passing all %d NO and %d YES instances (|U| = %d): %d"
      % (tried, len(inst[False]), len(inst[True]), nU, len(found)))
for f in found[:10]: print("  ", f)

# Unstructured random search: Pi = up to 14 random lessons (<= 3 ports) over U and |Z| <= 4 fresh ports.
best = 0; nrand = 60000; passed = 0
for t in range(nrand):
    nz = random.randint(1, 4); Z = list(range(nU + 1, nU + 1 + nz))
    pool = Ubits + Z
    Pi = list({mask(random.sample(pool, random.randint(1, 3))) for _ in range(random.randint(1, 14))})
    Pi = [L for L in Pi if L & mask(Z)]          # every patch lesson uses a fresh port
    score = 0
    for c in (False, True):
        for H in inst[c]:
            K = H + [(1 << v) | (1 << u) for u in Ubits] + Pi
            if unpredictable(K) != c: break
            score += 1
        else:
            continue
        break
    best = max(best, score)
    if score == len(inst[False]) + len(inst[True]): passed += 1
print("random patch families: %d; passing all instances: %d; best number of instances passed in order: %d"
      % (nrand, passed, best))
