"""Planted forgeries from the reduced {-1,0,1} relations (free order).

For each example e covered by a reduced {-1,0,1} kernel vector z (kernels/, kergen.py), orient z so that
z_e = 1, take S1 = {z = +1}, S2 = {z = -1}, and look for orders o1 of S1 and o2 of S2 in which every
member updates from w = 0 (randomised greedy). Then, with a common continuation c:
  R1 = o1 + c, a full epoch over all the data in which e updates;
  R2 = o2 + c, a sequence of examples of the data without e (S2 appears in o2 and again in c).
Equal final weights certify a planted forgery in the any-sequence sense (Thudi et al.). The script also
tries a one-epoch R2 (o2, then S1 - e, then the rest). Every success is checked by exact simulation.
Usage: python3 -I kerlat.py n k s seed beta"""
import sys, os, random, json
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from plant import data, sim, all_update_order, load_kernels

n, k, s, sd, beta = (int(a) for a in sys.argv[1:6])
X, Y = data(n, k, s, sd)
pm1, ker = load_kernels(n, k, s, sd, beta)
cov = set(i for z in pm1 for i in np.nonzero(z)[0])
rg = random.Random(sd + 5); thudi = 0; epoch = 0; noorder = 0
for e in sorted(cov):
    cands = [z if z[e] > 0 else -z for z in pm1 if z[e] != 0]
    got_t = got_e = False; anyorder = False
    for z in cands[:5]:
        S1 = [i for i in range(n) if z[i] == 1]; S2 = [i for i in range(n) if z[i] == -1]
        S1r = [i for i in S1 if i != e]
        for att in range(10):
            o1 = all_update_order(S1, X, Y, k, rg, 50); o2 = all_update_order(S2, X, Y, k, rg, 50)
            if o1 is None or o2 is None: continue
            anyorder = True
            rest = [i for i in range(n) if z[i] == 0]; rg.shuffle(rest)
            cont = rg.sample(S2, len(S2)) + rest
            R1 = o1 + cont; R2 = o2 + cont
            w1, u1 = sim(R1, X, Y, k); w2, _ = sim(R2, X, Y, k)
            assert sorted(R1) == list(range(n)) and e not in R2 and u1[R1.index(e)]
            if np.array_equal(w1, w2): got_t = True
            R2e = o2 + rg.sample(S1r, len(S1r)) + rest
            w2e, _ = sim(R2e, X, Y, k)
            if np.array_equal(w1, w2e): got_e = True
            if got_e: break
        if got_e: break
    thudi += got_t; epoch += got_e; noorder += (not anyorder)
print(json.dumps(dict(n=n, k=k, s=s, seed=sd, beta=beta, targets=len(cov), planted_thudi_certified=thudi,
                      planted_one_epoch_certified=epoch, no_all_update_order=noorder)), flush=True)
