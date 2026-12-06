"""Leak test: can simple local statistics tell planted triples from decoys? AUC (0.5 = no leak)."""
import random, numpy as np
from planted import gen
def auc(pos,neg):
    pos=np.array(pos); neg=np.array(neg)
    return float(((pos[:,None]>neg[None,:]).mean()+0.5*(pos[:,None]==neg[None,:]).mean()))
rng=random.Random(2)
for d in (4,5):
  for n in (240,960):
    stats={k:([],[]) for k in ("overlap2","nbr_overlap","second_order")}
    for _ in range(5):
        L=gen(n,d,rng)
        perm=None
        # recover plant: generator puts plant first then shuffles; rebuild by re-generating is impossible, so mark via perfect-matching check:
        inc=[[] for _ in range(n)]
        for j,T in enumerate(L):
            for e in T: inc[e].append(j)
        # planted triples are not identifiable from L alone; regenerate with the same RNG state trick instead:
        pass
    break
print("rewrite with plant labels")
