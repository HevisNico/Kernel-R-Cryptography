"""Interface relaxations: add extra lesson kinds (kind 4 = always legal) to the theta=0 gadget and see what breaks."""
import sys, random, subprocess, itertools
from gadget import build, P
from compose import emit

def run_extra(n, subsets, extra, restricted=True):
    net = build(n, subsets, ztheta=0)
    txt = emit(net, restricted).split("\n")
    lines = {}
    for i in range(n):
        for p in "abc": lines[f"{p}{i}"] = len(lines)
    head = txt[0].split(); head[2] = str(int(head[2]) + len(extra)); txt[0] = " ".join(head)
    ncell = len(net["cells"]); insert_at = 1 + ncell + len(net["lessons"])
    ex = [f"4 0 {len(L)} " + " ".join(str(lines[l]) for l in sorted(L)) for L in extra]
    txt = txt[:insert_at] + ex + txt[insert_at:]
    r = subprocess.run(["./bfs2", "40000000"], input="\n".join(txt), capture_output=True, text=True)
    if r.returncode: raise RuntimeError(r.stderr)
    out = r.stdout.split("\n"); m = len(subsets); NX = 1 << n
    fof = {x: tuple(P(tuple((x >> s) & 1 for s in S)) for S in subsets) for x in range(NX)}
    valid = garbage = mism = 0; bad_examples = []; ys = set()
    for ln in out[1:]:
        if not ln.startswith("F "): continue
        parts = ln.split(); ro = parts[1:1+m]; q = int(parts[1+m]); hx = parts[3+m]
        words = [int(hx[i:i+16], 16) for i in range(0, len(hx), 16)]
        xs = [x for x in range(NX) if (words[x//64] >> (x%64)) & 1]
        if not all(s in ("01","10") for s in ro): garbage += 1; continue
        valid += 1; y = tuple(int(s[1]) for s in ro); ys.add(y)
        bad = [x for x in xs if fof[x] != y]
        if q or bad: mism += 1; bad_examples.append((ro, q, len(bad), len(xs)))
    return dict(nodes=out[0], valid_finals=valid, garbage_finals=garbage, valid_finals_with_unsound_history=mism,
                y_realised=len(ys), image=len(set(fof.values())), examples=bad_examples[:4])

if __name__ == "__main__":
    n = 5; S = [(0,1,2,3,4)]
    tests = {
     "single line {a0}": [{"a0"}],
     "single line {c0}": [{"c0"}],
     "A_i u B_i": [{f"a{i}", f"b{i}", f"c{i}"} for i in range(n)],
     "rail-only {a_i,b_i}": [{f"a{i}", f"b{i}"} for i in range(n)],
     "E_partial (E minus bit 0)": [{f"a{i}" for i in range(1,n)} | {f"b{i}" for i in range(1,n)}],
     "E plus all c": [{f"a{i}" for i in range(n)} | {f"b{i}" for i in range(n)} | {f"c{i}" for i in range(n)}],
     "two-pair reads A0uA1": [{"a0","c0","a1","c1"}],
    }
    for k, ex in tests.items():
        try: print(k, run_extra(n, S, ex, True), flush=True)
        except RuntimeError as e: print(k, "ERR", str(e)[:80], flush=True)
    # composed: partial reads per gadget
    n = 6; rng = random.Random(1); S = [tuple(rng.sample(range(n), 5)) for _ in range(2)]
    ex = [{f"a{i}" for i in Sj} | {f"b{i}" for i in Sj} for Sj in S]
    print("n6m2 per-gadget partial reads", S, run_extra(n, S, ex, True), flush=True)
