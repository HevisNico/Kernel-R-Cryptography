"""Goldreich-predicate gadget on the guarded-cell model (closure.py / OrderNecessity.lean semantics).
Cell fires iff pulsed set nonempty and theta <= sum of pulsed gains (integer theta, theta=0 allowed as in Lean).
Silent pulsed cell: +1 on every pulsed port below cap. Firing cell writes nothing."""
import itertools, sys
from collections import deque

def P(y):  # y = tuple of 5 bits (x1..x5)
    return y[0] ^ y[1] ^ y[2] ^ (y[3] & y[4])

def build(n, subsets, ztheta=0, cap=1):
    """Race cells per input bit, per output j: 32 minterms (theta 5), Z1/Z0 (theta ztheta), O (theta 1)."""
    cells = []; name = []
    R = {}
    for i in range(n):
        R[(i, 1)] = len(cells); cells.append(([("x", f"a{i}"), ("x", f"c{i}")], 1)); name.append(f"R1_{i}")
        R[(i, 0)] = len(cells); cells.append(([("x", f"b{i}"), ("x", f"c{i}")], 1)); name.append(f"R0_{i}")
    outs = []
    for j, S in enumerate(subsets):
        M = {}
        for y in itertools.product((0, 1), repeat=5):
            M[y] = len(cells); cells.append(([("c", R[(S[k], y[k])]) for k in range(5)], 5)); name.append(f"M{j}_{''.join(map(str,y))}")
        z = {}
        for v in (0, 1):
            z[v] = len(cells); cells.append(([("c", M[y]) for y in M if P(y) == v], ztheta)); name.append(f"Z{v}_{j}")
        o = len(cells); cells.append(([("c", z[0]), ("c", z[1])], 1)); name.append(f"O_{j}")
        outs.append(o)
    lessons = {}
    for i in range(n):
        lessons[f"A{i}"] = frozenset({f"a{i}", f"c{i}"})
        lessons[f"B{i}"] = frozenset({f"b{i}", f"c{i}"})
    lessons["E"] = frozenset([f"a{i}" for i in range(n)] + [f"b{i}" for i in range(n)])
    offs = []; idx = 0
    for ports, th in cells:
        offs.append(idx); idx += len(ports)
    return dict(cells=cells, name=name, lessons=lessons, offs=offs, nports=idx, outs=outs, n=n, subsets=subsets, cap=cap)

def step(net, g, L):
    cells, offs, cap = net["cells"], net["offs"], net["cap"]
    g = bytearray(g); fired = []; wrote = False
    for c, (ports, th) in enumerate(cells):
        o = offs[c]
        pul = [k for k, (t, i) in enumerate(ports) if (t == "x" and i in L) or (t == "c" and fired[i])]
        if not pul:
            fired.append(False); continue
        s = sum(g[o + k] for k in pul)
        if s >= th:
            fired.append(True)
        else:
            fired.append(False)
            for k in pul:
                if g[o + k] < cap:
                    g[o + k] += 1; wrote = True
    return bytes(g), wrote

def readout(net, g):
    """Per output j: (gain of O_j's z0 port, gain of O_j's z1 port)."""
    return tuple((g[net["offs"][o]], g[net["offs"][o] + 1]) for o in net["outs"])

def bfs(net, restricted=True, limit=5_000_000):
    """Nodes = (gains, per-pair presentation count capped at 2, per-pair first lesson).
    x_i := 1 iff the first lived lesson of pair i is A_i (read off the history, carried alongside).
    restricted: E is legal only once every pair has had >= 2 presentations."""
    n = net["n"]; les = net["lessons"]
    start = (bytes(net["nports"]), (0,) * n, (None,) * n)
    seen = {start}; q = deque([start]); finals = {}
    while q:
        g, cnt, first = q.popleft()
        legal = [k for k in les if k != "E" or (not restricted) or min(cnt) >= 2]
        frozen = True
        for k in legal:
            g2, wrote = step(net, g, les[k])
            if wrote: frozen = False
            cnt2, first2 = cnt, first
            if k != "E":
                i = int(k[1:]); cnt2 = cnt[:i] + (min(2, cnt[i] + 1),) + cnt[i+1:]
                if first[i] is None: first2 = first[:i] + (1 if k[0] == "A" else 0,) + first[i+1:]
            node = (g2, cnt2, first2)
            if node not in seen:
                seen.add(node); q.append(node)
                if len(seen) > limit: raise RuntimeError("limit")
        if frozen:
            finals.setdefault(g, set()).add(first)
    return finals, len(seen)

def f_of(net, x):
    return tuple(P(tuple(x[s] for s in S)) for S in net["subsets"])

def check(net, restricted=True, verbose=True):
    finals, nseen = bfs(net, restricted)
    n = net["n"]; bad = 0; spurious = 0
    outs_seen = {}
    xs_covered = set()
    for g, xset in finals.items():
        ro = readout(net, g)
        valid = all(a + b == 1 for a, b in ro)
        y = tuple(b for a, b in ro)
        if not valid or None in [v for x in xset for v in x]:
            spurious += 1; continue
        for x in xset:
            xs_covered.add(x)
            if f_of(net, x) != y: bad += 1
        outs_seen.setdefault(y, []).append(g)
    allx = set(itertools.product((0, 1), repeat=n))
    imgs = {f_of(net, x) for x in allx}
    res = dict(nodes=nseen, finals=len(finals), spurious_finals=spurious, history_output_mismatches=bad,
               x_reaching_some_final=len(xs_covered), all_x=len(allx),
               finals_per_output=sorted({len(v) for v in outs_seen.values()}),
               outputs_realised=len(outs_seen), image_size=len(imgs))
    # hiding: does the final state depend only on f(x)?
    res["state_is_function_of_f"] = all(len(v) == 1 for v in outs_seen.values())
    if verbose: print(res)
    return res, finals

if __name__ == "__main__":
    net = build(5, [(0, 1, 2, 3, 4)], ztheta=int(sys.argv[1]) if len(sys.argv) > 1 else 0)
    check(net, restricted=True)
