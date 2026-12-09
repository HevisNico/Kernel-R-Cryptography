# Task 2b: random triples filtered by C2 (no unit-propagation conflict); largest k with all ntri coverable, and
# "trap" sizes: coverable rho=(IN,OUT) with S=ports(rho) such that adding one lesson L's ports makes it uncoverable.
import sys, random, json, time
from multiprocessing import Pool
from t2 import Tri, rand_packing, make
def rtest(T, rng, ntri, level):
    n = T.n; res = []; lastok = 0
    for k in range(1, n // 3 + 1):
        cov = tot = rej = 0
        while tot < ntri and rej < 30 * ntri:
            S = rng.sample(range(n), k); IN = rand_packing(T, k, rng)
            OUT = rng.sample([j for j in range(T.m) if j not in IN], k)
            if not T.compat(S, IN, OUT, level): rej += 1; continue
            tot += 1; cov += T.coverable(S, IN, OUT) is not None
        res.append((k, cov, tot, rej))
        if tot and cov == tot and lastok == k - 1: lastok = k
        if tot < 20 or cov < 0.5 * tot: break
    return lastok, res
def job(arg):
    n, d, fam, seed, ntri = arg; rng = random.Random(seed * 13 + n)
    for s2 in range(50):
        C, _ = make(n, d, fam, seed + 1000 * s2); T = Tri(n, C)
        if T.coverable(list(range(n)), [], []) is None: break
    t = time.time(); k2, det = rtest(T, rng, ntri, 2)
    return dict(n=n, d=d, fam=fam, seed=seed, rand_k_C2=k2, detail=det, time=round(time.time() - t, 1))
if __name__ == '__main__':
    args = [(n, d, fam, s, 200) for n in (30, 60, 90) for d in (4, 5) for fam in ('rand', 'girth') for s in range(1)]
    with Pool(int(sys.argv[2])) as p, open(sys.argv[1], 'a') as f:
        for r in p.imap_unordered(job, args):
            f.write(json.dumps(r) + '\n'); f.flush(); print(r['n'], r['d'], r['fam'], r['seed'], 'kC2', r['rand_k_C2'], r['detail'][-3:], r['time'], flush=True)
