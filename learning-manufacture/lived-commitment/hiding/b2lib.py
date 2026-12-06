"""B2 library: instance generator (same as natural/plurality/plural.make), greedy, DLX enumeration, greedy weights."""
import random, subprocess, os, math
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
DLX = os.path.join(HERE, 'dlx'); WEIGHT = os.path.join(HERE, 'weight')

def make(n, c, seed):
    rng = random.Random(seed)
    k = int(round(c * n))
    L = sorted({tuple(sorted(rng.sample(range(n), 3))) for _ in range(k)})
    masks = [(1 << a) | (1 << b) | (1 << d) for a, b, d in L]
    order = list(range(len(L))); rng.shuffle(order)
    return rng, L, masks, order

def greedy(masks, order):
    used = 0; P = []
    for j in order:
        m = masks[j]
        if not (used & m): used |= m; P.append(j)
    return used, frozenset(P)

def enumerate_covers(W, L, masks, n, cap, tlim):
    inside = [j for j, m in enumerate(masks) if m & W == m]
    ports = [p for p in range(n) if W >> p & 1]; pid = {p: i for i, p in enumerate(ports)}
    inp = f"{len(ports)} {len(inside)}\n" + "".join(" ".join(str(pid[p]) for p in L[j]) + "\n" for j in inside)
    res = subprocess.run([DLX, str(cap), str(tlim)], input=inp, capture_output=True, text=True, timeout=tlim + 120)
    lines = res.stdout.strip().split("\n"); end = lines[-1].split(); assert end[0] == 'END'
    sols = [tuple(sorted(inside[int(x)] for x in ln.split())) for ln in lines[:-1]]
    return sols, end[2] == '1', inside

def weights(L, n, covers, mode, S=0, gamma=1.0, seed=1):
    """log Pr_order[greedy outputs cover] (natural log) for each cover. mode 0 exact DP, 1 importance sampling."""
    inp = [f"{n} {len(L)}\n"] + [f"{a} {b} {d}\n" for a, b, d in L]
    inp += [f"{len(cv)} " + " ".join(map(str, cv)) + "\n" for cv in covers]
    res = subprocess.run([WEIGHT, str(mode), str(S), str(gamma), str(seed)], input="".join(inp),
                         capture_output=True, text=True)
    if res.returncode != 0: raise RuntimeError(res.stderr)
    out = np.array([[float(x) for x in ln.split()] for ln in res.stdout.strip().split("\n")])
    return out[:, 0], out[:, 1], out[:, 2]

def entropies(logw):
    """returns (Hinf, H) in bits for distribution proportional to exp(logw)."""
    lw = np.asarray(logw, float); mx = lw.max(); w = np.exp(lw - mx); Zs = w.sum(); p = w / Zs
    Hinf = -math.log2(p.max())
    nz = p[p > 0]
    H = float(-(nz * np.log2(nz)).sum())
    return Hinf, H, p
