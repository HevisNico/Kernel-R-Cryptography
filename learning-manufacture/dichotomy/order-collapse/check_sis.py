"""Check of lean/ForgerySIS.lean by simulation in Z_q.

Random update vectors u_i in Z_q^k, random batches, a guard that depends on the weights (hash-like),
an honest run in which e updates, and forged runs over the other examples found by random search
when a collision exists (small q, so that collisions happen). Checks:
  (a) final weights = sum over updates of u_i (mod q), for every run (brunG_eq);
  (b) for every forged run with the same final weights: z = counts(honest) - counts(forged) is
      nonzero, z . u = 0 (mod q), and |z_i| <= max(number of updates of the two runs).
"""
import random, sys
def run(u, batches, guard, k, q):
    w = (0,) * k; cnt = {}
    for B in batches:
        upd = [i for i in B if guard(w, i)]
        for i in upd:
            w = tuple((w[f] + u[i][f]) % q for f in range(k)); cnt[i] = cnt.get(i, 0) + 1
    return w, cnt
def main(trials, seed):
    rng = random.Random(seed); bad_a = bad_b = found = 0
    for _ in range(trials):
        q = rng.choice([3, 4, 5, 8]); k = rng.randint(1, 3); n = rng.randint(3, 7); b = rng.randint(1, 3)
        u = [tuple(rng.randrange(q) for _ in range(k)) for _ in range(n)]
        salt = rng.random()
        guard = lambda w, i, s=salt: (hash((w, i, s)) % 3) != 0
        bs = [[rng.randrange(n) for _ in range(b)] for _ in range(rng.randint(1, 5))]
        w, c = run(u, bs, guard, k, q)
        tot = tuple(sum(c.get(i, 0) * u[i][f] for i in range(n)) % q for f in range(k))
        if tot != w: bad_a += 1
        es = [i for i in c]
        if not es: continue
        e = rng.choice(es); others = [i for i in range(n) if i != e]
        for _ in range(200):
            bs2 = [[rng.choice(others) for _ in range(b)] for _ in range(rng.randint(1, 6))]
            w2, c2 = run(u, bs2, guard, k, q)
            if w2 != w: continue
            found += 1
            z = [c.get(i, 0) - c2.get(i, 0) for i in range(n)]
            ok = any(z) and all(sum(z[i] * u[i][f] for i in range(n)) % q == 0 for f in range(k)) \
                 and all(abs(x) <= max(sum(c.values()), sum(c2.values())) for x in z)
            if not ok: bad_b += 1
            break
    print(f"(a) final weights = sum of updates: {trials} runs, mismatches {bad_a}")
    print(f"(b) forged runs found with the same weights: {found}; short kernel vector property violated: {bad_b}")
if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 3000, 20261211)
