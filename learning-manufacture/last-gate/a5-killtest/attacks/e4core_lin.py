import random
def collisions(W):
    cnt={}
    for j,w in enumerate(W):
        for a in range(3):
            for b in range(a+1,3):
                cnt.setdefault(frozenset((w[a],w[b])),[]).append(j)
    return [l for l in cnt.values() if len(l)>1]
def make_linear(W,rng):
    W=[list(w) for w in W]
    for it in range(400000):
        bad=collisions([tuple(w) for w in W])
        if not bad: return [tuple(w) for w in W]
        j=rng.choice(rng.choice(bad)); k=rng.randrange(len(W)); a=rng.randrange(3); b=rng.randrange(3)
        if k==j or W[j][a] in W[k] or W[k][b] in W[j]: continue
        before=len(bad); W[j][a],W[k][b]=W[k][b],W[j][a]
        if len(collisions([tuple(w) for w in W]))>before: W[j][a],W[k][b]=W[k][b],W[j][a]
    raise RuntimeError('no linear repair')
