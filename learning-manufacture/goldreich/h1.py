"""Variant H1: thresholds in {1,5}, cap 1 (no theta=0). Lock cell L on line s, O_j gets a third port from L.
Lessons: A_i, B_i, E (all rails + s), sweeps W_{j,y} (rails of y on S_j + s). Usage: h1.py n m seed restricted"""
import itertools, sys, random, subprocess
from gadget import P

def build_h1(n, subsets):
    cells = []; R = {}
    for i in range(n):
        R[(i,1)] = len(cells); cells.append(([("x", f"a{i}"), ("x", f"c{i}")], 1))
        R[(i,0)] = len(cells); cells.append(([("x", f"b{i}"), ("x", f"c{i}")], 1))
    Lc = len(cells); cells.append(([("x", "s")], 1))
    outs = []
    for j, S in enumerate(subsets):
        M = {}
        for y in itertools.product((0,1), repeat=5):
            M[y] = len(cells); cells.append(([("c", R[(S[k], y[k])]) for k in range(5)], 5))
        z = {}
        for v in (0,1):
            z[v] = len(cells); cells.append(([("c", M[y]) for y in M if P(y) == v], 1))
        o = len(cells); cells.append(([("c", z[0]), ("c", z[1]), ("c", Lc)], 1)); outs.append(o)
    lessons = {}
    for i in range(n):
        lessons[f"A{i}"] = (0, i, {f"a{i}", f"c{i}"}); lessons[f"B{i}"] = (1, i, {f"b{i}", f"c{i}"})
    lessons["E"] = (2, 0, {f"a{i}" for i in range(n)} | {f"b{i}" for i in range(n)} | {"s"})
    for j, S in enumerate(subsets):
        for y in itertools.product((0,1), repeat=5):
            lessons[f"W{j}_{y}"] = (3, 0, {(f"a{S[k]}" if y[k] else f"b{S[k]}") for k in range(5)} | {"s"})
    offs = []; idx = 0
    for ports, th in cells: offs.append(idx); idx += len(ports)
    return cells, lessons, offs, outs

def run(n, subsets, restricted=True):
    cells, lessons, offs, outs = build_h1(n, subsets)
    lines = {}
    for i in range(n):
        for p in "abc": lines[f"{p}{i}"] = len(lines)
    lines["s"] = len(lines)
    out = [f"{len(cells)} {n} {len(lessons)} {int(restricted)}"]
    for ports, th in cells:
        out.append(f"{th} {len(ports)} " + " ".join(f"{0 if t=='x' else 1} {lines[i] if t=='x' else i}" for t, i in ports))
    for k, (kind, pair, L) in lessons.items():
        out.append(f"{kind} {pair} {len(L)} " + " ".join(str(lines[l]) for l in sorted(L)))
    out.append(f"{len(outs)} " + " ".join(str(offs[o]) for o in outs))
    r = subprocess.run(["./bfs2", "40000000"], input="\n".join(out) + "\n", capture_output=True, text=True)
    if r.returncode: raise RuntimeError(r.stderr)
    res = r.stdout.split("\n"); head = res[0].split(); m = len(subsets); NX = 1 << n
    fof = {x: tuple(P(tuple((x >> s) & 1 for s in S)) for S in subsets) for x in range(NX)}
    spur = mism = 0; cov = set(); per = {}; ones_all = []
    for ln in res[1:]:
        if not ln.startswith("F "): continue
        parts = ln.split(); ro = parts[1:1+m]; q = int(parts[1+m]); ones = int(parts[2+m]); hx = parts[3+m]
        words = [int(hx[i:i+16], 16) for i in range(0, len(hx), 16)]
        xs = [x for x in range(NX) if (words[x//64] >> (x%64)) & 1]
        if q or not all(s in ("01","10") for s in ro): spur += 1; continue
        y = tuple(int(s[1]) for s in ro)
        for x in xs:
            cov.add(x); mism += fof[x] != y
        per.setdefault(y, []).append(ones)
    return dict(n=n, m=m, restricted=restricted, nodes=int(head[1]), final_nodes=int(head[3]), finals=int(head[5]),
                spurious=spur, mismatches=mism, x_covered=len(cov), NX=NX, image=len(set(fof.values())),
                max_finals_per_output=max(len(v) for v in per.values()), nports=offs[-1] + len(cells[-1][0]),
                ones_in_finals=sorted({o for v in per.values() for o in v}))

if __name__ == "__main__":
    n, m, seed, restr = map(int, sys.argv[1:5])
    rng = random.Random(seed); subsets = [tuple(rng.sample(range(n), 5)) for _ in range(m)]
    print(run(n, subsets, bool(restr)), flush=True)
