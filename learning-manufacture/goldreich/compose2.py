"""Compose m gadgets over n shared input bits; exhaustive BFS via ./bfs (C). Usage: compose.py n m seed restricted ztheta"""
import sys, random, subprocess, itertools
from gadget import build, P

def emit(net, restricted):
    n = net["n"]; lines = {}
    for i in range(n):
        for p in "abc": lines[f"{p}{i}"] = len(lines)
    out = [f"{len(net['cells'])} {n} {len(net['lessons'])} {int(restricted)}"]
    for ports, th in net["cells"]:
        out.append(f"{th} {len(ports)} " + " ".join(f"{0 if t=='x' else 1} {lines[i] if t=='x' else i}" for t, i in ports))
    for k, L in net["lessons"].items():
        kind = 2 if k == "E" else (0 if k[0] == "A" else 1); pair = 0 if k == "E" else int(k[1:])
        out.append(f"{kind} {pair} {len(L)} " + " ".join(str(lines[l]) for l in sorted(L)))
    out.append(f"{len(net['outs'])} " + " ".join(str(net["offs"][o]) for o in net["outs"]))
    return "\n".join(out) + "\n"

def run(n, subsets, restricted=True, ztheta=0, capstore=30_000_000):
    net = build(n, subsets, ztheta=ztheta)
    r = subprocess.run(["./bfs2", str(capstore)], input=emit(net, restricted), capture_output=True, text=True)
    if r.returncode: raise RuntimeError(r.stderr)
    lines = r.stdout.split("\n"); head = lines[0].split()
    nodes, fnodes, nf = int(head[1]), int(head[3]), int(head[5])
    m = len(subsets); NX = 1 << n
    fof = {x: tuple(P(tuple((x >> s) & 1 for s in S)) for S in subsets) for x in range(NX)}
    spurious = 0; mism = 0; covered = set(); per_out = {}; garbage = []
    for ln in lines[1:]:
        if not ln.startswith("F "): continue
        parts = ln.split(); ro = parts[1:1 + m]; q = int(parts[1 + m]); ones = int(parts[2 + m]); hexs = parts[3 + m]
        words = [int(hexs[i:i + 16], 16) for i in range(0, len(hexs), 16)]
        xs = [x for x in range(NX) if (words[x // 64] >> (x % 64)) & 1]
        valid = all(s in ("01", "10") for s in ro) and not q
        if not valid:
            spurious += 1; garbage.append((ro, q, len(xs))); continue
        y = tuple(int(s[1]) for s in ro)
        for x in xs:
            covered.add(x)
            if fof[x] != y: mism += 1
        per_out.setdefault(y, []).append(ones)
    img = set(fof.values())
    return dict(n=n, m=m, subsets=subsets, restricted=restricted, ztheta=ztheta, nodes=nodes, final_nodes=fnodes,
                finals=nf, spurious=spurious, garbage_all_have_11=all(("11" in ro) for ro,q,k in garbage), garbage_with_unlived_pair=sum(q for ro,q,k in garbage), garbage_ex=garbage[:3], mismatches=mism, x_covered=len(covered), NX=NX,
                image=len(img), outputs_realised=len(per_out), max_finals_per_output=max(len(v) for v in per_out.values()),
                hiding=all(len(v) == 1 for v in per_out.values()) and len(per_out) == len(img))

if __name__ == "__main__":
    n, m, seed, restr, zt = map(int, sys.argv[1:6])
    rng = random.Random(seed)
    subsets = [tuple(rng.sample(range(n), 5)) for _ in range(m)]
    print(run(n, subsets, bool(restr), zt), flush=True)
