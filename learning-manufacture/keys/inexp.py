"""Search for 'inexpressible lived': two reachable finals (same net, same curriculum, different orders)
with different gains but identical observations under every possible input subset (all 2^n_ext - 1 probes),
for observers of increasing power. Non-writing reads only (frozen copy)."""
import os
import sys, itertools, random
sys.path.insert(0, os.path.join(os.environ.get("KERNEL_R", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "kernel-R")), "research/order-necessity"))
from closure import make_net, reachable_finals

def observe(cells, g, X):
    """Propagate input X without writing. Return per-cell (pulsed set, fired, margin)."""
    idx = 0; offs = []
    for ports, th in cells: offs.append(idx); idx += len(ports)
    fired = []; out = []
    for c, (ports, th) in enumerate(cells):
        o = offs[c]
        pul = tuple(k for k, (t, i) in enumerate(ports) if (t == "x" and i in X) or (t == "c" and fired[i]))
        if not pul:
            fired.append(0); out.append((pul, 0, None)); continue
        s = sum(g[o + k] for k in pul)
        f = 1 if s >= th else 0
        fired.append(f); out.append((pul, f, s - th))
    return out

def signature(cells, g, probes, mode):
    sig = []
    for X in probes:
        o = observe(cells, g, X)
        if mode == "bin_out": sig.append(o[-1][1])
        elif mode == "bin_all": sig.append(tuple(x[1] for x in o))
        elif mode == "ana_out": sig.append((o[-1][1], o[-1][2]))
        elif mode == "ana_all": sig.append(tuple((x[1], x[2]) for x in o))
    return tuple(sig)

MODES = ["bin_out", "bin_all", "ana_out", "ana_all"]
seed = int(sys.argv[1]); N = int(sys.argv[2]); C = int(sys.argv[3]) if len(sys.argv) > 3 else 4
rng = random.Random(seed)
tot = dict(nets=0, multi=0, pairs=0); hid = {m: 0 for m in MODES}; netshid = {m: 0 for m in MODES}
examples = []
for trial in range(N):
    n_ext = rng.choice([2, 3]); n_cells = rng.choice([2, 3, 4])
    cells = make_net(rng, n_ext, n_cells)
    alls = [frozenset(s) for r in range(1, n_ext + 1) for s in itertools.combinations(range(n_ext), r)]
    lessons = rng.sample(alls, rng.randint(1, len(alls)))
    F, _ = reachable_finals(cells, lessons, C)
    if F is None: continue
    tot["nets"] += 1
    F = sorted(F)
    if len(F) < 2: continue
    tot["multi"] += 1
    sigs = {m: [signature(cells, f, alls, m) for f in F] for m in MODES}
    flag = {m: False for m in MODES}
    for a, b in itertools.combinations(range(len(F)), 2):
        tot["pairs"] += 1
        for m in MODES:
            if sigs[m][a] == sigs[m][b]:
                hid[m] += 1; flag[m] = True
                if m == "ana_all" and len(examples) < 5: examples.append((cells, lessons, F[a], F[b]))
    for m in MODES: netshid[m] += flag[m]
print("seed", seed, "C", C, tot)
for m in MODES: print(f"  {m}: indistinguishable pairs {hid[m]}  nets with such a pair {netshid[m]}")
for cells, lessons, x, y in examples:
    print("EX cells", cells, "lessons", [sorted(l) for l in lessons], "\n   ", x, "\n   ", y)
