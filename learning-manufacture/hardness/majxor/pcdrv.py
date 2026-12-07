"""Minimal GF(2) PC refutation degree for MAJ5∘XOR_r (x-only axioms: the multilinear violation
indicator of each constraint, degree 4).  usage: pcdrv.py r delta n count maxcols [dmax]
Uses gen.gen with seeds 0,1,...; skips satisfiable instances.  Appends to pc.jsonl."""
import sys, json, subprocess, numpy as np
from gen import gen, aux_cnf
r, delta, n, cnt, maxcols = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
dmax = int(sys.argv[6]) if len(sys.argv) > 6 else 9
k = 5 * r
a = np.arange(1 << k)
blk = [np.zeros(1 << k, dtype=np.int64) for _ in range(5)]
for i in range(k): blk[i // r] ^= (a >> i) & 1
TT = (sum(blk) >= 3).astype(np.uint8)
def mobius(v):
    c = v.copy()
    for i in range(k):
        c = c.reshape(-1, 2, 1 << i); c[:, 1] ^= c[:, 0]; c = c.reshape(-1)
    return c
COEF = {yj: np.nonzero(mobius((TT != yj).astype(np.uint8)))[0] for yj in (0, 1)}
def sat(S, y):
    if n <= 26:
        x = np.arange(1 << n, dtype=np.uint32); alive = np.ones(1 << n, bool)
        for Sj, yj in zip(S, y):
            idx = np.zeros(1 << n, dtype=np.uint32)
            for kk, v in enumerate(Sj): idx |= ((x >> v) & 1) << kk
            alive &= TT[idx] == yj
            if not alive.any(): return False
        return True
    from pysat.solvers import Cadical153
    s = Cadical153(bootstrap_with=aux_cnf(n, S, y, r)); res = s.solve(); s.delete(); return res
def run(d, polys):
    lines = [f"2 {n} {d} {maxcols} 0", str(len(polys))] + [str(len(t)) + " " + " ".join(f"1 {mk}" for mk in t) for t in polys]
    out = subprocess.run(['./pc'], input="\n".join(lines) + "\n", capture_output=True, text=True).stdout.strip()
    if out.startswith('skip') or not out: return None
    return dict(kv.split('=') for kv in out.split())
done = 0; seed = 0
while done < cnt:
    S, y = gen(n, delta, seed, r); seed += 1
    if sat(S, y): continue
    polys = []
    for Sj, yj in zip(S, y):
        terms = []
        for msk in COEF[yj]:
            mm = 0
            for kk in range(k):
                if msk >> kk & 1: mm |= 1 << Sj[kk]
            terms.append(int(mm))
        polys.append(terms)
    rec = dict(r=r, delta=delta, n=n, seed=seed - 1, pc=None, runs=[])
    for d in range(4, dmax + 1):
        o = run(d, polys)
        if o is None: rec['pc_lb'] = d - 1; break
        rec['runs'].append(dict(d=d, N=o['N'], pc=o['pc'], secs=o['secs']))
        if o['pc'] == '1': rec['pc'] = d; break
    open('pc.jsonl', 'a').write(json.dumps(rec) + '\n')
    print(json.dumps(rec), flush=True); done += 1
