"""GF(3) (and GF(5)) cover equations on the main targets (PA, MAJ5): does Gauss mod q refute random b?"""
import sys, random, json
sys.path.insert(0, '.')
from ktarget import *
import numpy as np
def cover_eq_mod(G, s, q):
    cand = inside(G, s); H = set(G.H)
    ports = [p for p in s if p not in H]; pi = {p: i for i, p in enumerate(ports)}; nc = len(cand)
    M = np.zeros((len(ports), nc + 1), dtype=np.int64)
    for c, li in enumerate(cand):
        for p in G.les[li]: M[pi[p], c] = 1
    M[:, nc] = 1; r = 0
    for c in range(nc):
        nzr = np.nonzero(M[r:, c] % q)[0]
        if len(nzr) == 0: continue
        piv = r + nzr[0]; M[[r, piv]] = M[[piv, r]]
        M[r] = (M[r] * pow(int(M[r, c]), -1, q)) % q
        for i in np.nonzero(M[:, c] % q)[0]:
            if i != r: M[i] = (M[i] - M[i, c] * M[r]) % q
        r += 1
        if r == M.shape[0]: break
    for i in range(r, M.shape[0]):
        if M[i, nc] % q and not (M[i, :nc] % q).any(): return False
    return True
random.seed(9); out = open('logs/gfq_on_target.jsonl', 'w')
for Pn, P in [('PA', PA), ('MAJ5', MAJ5)]:
    for n in [12, 16, 24]:
        for trial in range(4):
            W = random_wiring(n, 2 * n); G = Gadget(P, W, n)
            x = [random.randint(0, 1) for _ in range(n)]; bp = evalf(P, W, x)
            br = [random.randint(0, 1) for _ in range(2 * n)]
            rec = dict(P=Pn, n=n, trial=trial)
            for q in (3, 5):
                rec['gf%d_planted' % q] = cover_eq_mod(G, G.state_b(bp), q)
                rec['gf%d_random' % q] = cover_eq_mod(G, G.state_b(br), q)
            out.write(json.dumps(rec) + '\n'); out.flush(); print(rec, flush=True)
