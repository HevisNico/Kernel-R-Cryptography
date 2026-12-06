"""Front-end F + Goldreich gadget, exhaustive BFS over ALL subsets of F's external lines.
Variants: 'bare'  = OR gates only (no protection)
          'garble'= gates + capped >=2-line detectors that garble every writable cell
          'full'  = garble + per-pair R3 tamper latch (K_i, S_i, W_i)
Usage: iface.py n m variant allmasks"""
import itertools, sys, subprocess

def P5(y): return y[0] ^ y[1] ^ y[2] ^ (y[3] & y[4])

SUBSETS = {3: [(0, 1, 2, 0, 1), (2, 0, 1, 2, 0)],
           4: [(0, 1, 2, 3, 0), (3, 2, 1, 0, 1)],
           5: [(0, 1, 2, 3, 4), (4, 2, 0, 1, 3)]}

def build(n, subsets, variant):
    LA = lambda i: i; LB = lambda i: n + i; LE = 2 * n; NL = 2 * n + 1
    cells = []; names = []
    def add(name, ports, th):
        cells.append((ports, th)); names.append(name); return len(cells) - 1
    X = lambda l, pre=0: ("x", l, pre); Cc = lambda c, pre=0: ("c", c, pre)
    garble = variant in ("garble", "full")
    D = []
    if garble:  # 5 identical capped detectors: theta 2 over all 2n+1 lines, every port preset at cap
        for k in range(5): D.append(add(f"D2_{k}", [X(l, 1) for l in range(NL)], 2))
    G = lambda need: [Cc(D[k], 1) for k in range(need)] if garble else []
    # capped gate cells (pure logic)
    ga = [add(f"ga{i}", [X(LA(i), 1), X(LE, 1)], 1) for i in range(n)]
    gb = [add(f"gb{i}", [X(LB(i), 1), X(LE, 1)], 1) for i in range(n)]
    gc = [add(f"gc{i}", [X(LA(i), 1), X(LB(i), 1)], 1) for i in range(n)]
    tamper = []
    if variant == "full":
        for i in range(n):
            K = add(f"K{i}", [Cc(gc[i])] + G(1), 1)            # learns on 1st presentation, fires from 2nd on
            S = add(f"S{i}", [Cc(K, 1), X(LE, 1)], 1)          # capped OR(K_i, L_E)
            Wc = add(f"W{i}", [Cc(S), X(LE)] + G(1), 1)        # u <- S_i (learnable), v <- L_E (learnable) = tamper bit
            tamper.append((Wc, 1))
    R = {}
    for i in range(n):
        R[(i, 1)] = add(f"R1_{i}", [Cc(ga[i]), Cc(gc[i])] + G(1), 1)
        R[(i, 0)] = add(f"R0_{i}", [Cc(gb[i]), Cc(gc[i])] + G(1), 1)
    outs = []
    for j, S in enumerate(subsets):
        M = {}
        for y in itertools.product((0, 1), repeat=5):
            M[y] = add(f"M{j}_{''.join(map(str, y))}", [Cc(R[(S[k], y[k])]) for k in range(5)] + G(5), 5)
        z = {v: add(f"Z{v}_{j}", [Cc(M[y]) for y in M if P5(y) == v], 0) for v in (0, 1)}
        outs.append(add(f"O{j}", [Cc(z[0]), Cc(z[1])] + G(1), 1))
    offs = []; idx = 0
    for ports, th in cells: offs.append(idx); idx += len(ports)
    return dict(cells=cells, names=names, offs=offs, NP=idx, outs=outs, tamper=tamper, n=n, NL=NL, subsets=subsets)

def emit(net, allmasks):
    out = [f"{len(net['cells'])} {net['NL']} {net['n']} {int(allmasks)}"]
    for ports, th in net["cells"]:
        out.append(f"{th} {len(ports)} " + " ".join(f"{0 if t == 'x' else 1} {i} {p}" for t, i, p in ports))
    return "\n".join(out) + "\n"

def static_garble_check(net):
    """Every cell with a learnable port must carry >= theta of preset garble gain from detectors;
    detectors must be fully capped (non-recording) and fire on every >=2-line lesson."""
    D = [c for c, nm in enumerate(net["names"]) if nm.startswith("D2")]
    bad = []
    for c, (ports, th) in enumerate(net["cells"]):
        learnable = any(p == 0 for _, _, p in ports)
        if not learnable or th == 0: continue
        gg = sum(p for t, i, p in ports if t == "c" and i in D)
        if gg < th: bad.append(net["names"][c])
    return bad

def run(n, m, variant, allmasks, cap=30_000_000):
    subsets = SUBSETS[n][:m]
    net = build(n, subsets, variant)
    r = subprocess.run(["./bfs", str(cap)], input=emit(net, allmasks), capture_output=True, text=True)
    if r.returncode: raise RuntimeError(r.stderr)
    lines = r.stdout.strip().split("\n"); h = lines[0].split()
    res = dict(n=n, m=m, variant=variant, allmasks=allmasks, cells=len(net["cells"]), ports=net["NP"],
               lessons=(2 ** net["NL"] - 1) if allmasks else net["NL"],
               nodes=int(h[1]), final_nodes=int(h[3]), finals=int(h[5]), garble_leaks=int(h[7]))
    NX = 1 << n
    fof = {x: tuple(P5(tuple((x >> s) & 1 for s in S)) for S in subsets) for x in range(NX)}
    getb = lambda g, p: (g[p >> 3] >> (p & 7)) & 1
    valid = invalid = viol = qviol = 0; per_y = {}; inv_kinds = {}; covered = set()
    for ln in lines[1:]:
        _, hexg, q, hx = ln.split()
        g = bytes.fromhex(hexg); q = int(q); xm = int(hx, 16)
        # x bitmask: words printed most-significant? words are printed in order w=0.., each 16 hex
        words = [int(hx[i:i + 16], 16) for i in range(0, len(hx), 16)]
        xs = [x for x in range(NX) if (words[x // 64] >> (x % 64)) & 1]
        ro = tuple((getb(g, net["offs"][o]), getb(g, net["offs"][o] + 1)) for o in net["outs"])
        tb = tuple(getb(g, net["offs"][c] + k) for c, k in net["tamper"])
        ok = all(a + b == 1 for a, b in ro) and not any(tb)
        if not ok:
            if all(a + b == 1 for a, b in ro):
                yy = tuple(b for a, b in ro); tam_masked_wrong = sum(fof[x] != yy for x in xs) + (1 if q else 0)
                res["tamper_only_finals"] = res.get("tamper_only_finals", 0) + 1
                res["tamper_only_would_be_violations"] = res.get("tamper_only_would_be_violations", 0) + tam_masked_wrong
            invalid += 1; key = ("".join(f"{a}{b}" for a, b in ro), "T" if any(tb) else "-")
            inv_kinds[key] = inv_kinds.get(key, 0) + 1; continue
        valid += 1; y = tuple(b for a, b in ro)
        if q: qviol += 1
        for x in xs:
            covered.add(x)
            if fof[x] != y: viol += 1
        per_y.setdefault(y, []).append(g)
    res.update(valid_finals=valid, invalid_finals=invalid, violations_fx_ne_y=viol, violations_x_undefined=qviol,
               x_covered=len(covered), NX=NX, image=len(set(fof.values())), outputs_realised=len(per_y),
               hiding_state_fn_of_y=all(len(v) == 1 for v in per_y.values()),
               invalid_kinds=dict(sorted(inv_kinds.items())), static_garble_bad=static_garble_check(net) if variant != "bare" else None)
    return res

if __name__ == "__main__":
    n, m, variant, allm = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], int(sys.argv[4])
    print(run(n, m, variant, bool(allm)), flush=True)
