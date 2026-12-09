"""Random order, model A: the forger adds crafted teacher-consistent rows for ONE target e before the data
are committed; the order is then a uniform permutation (mc.c), or E permutations (mc2.c). Strategies:
  dup   : c exact copies of e                         (degenerate: e's content stays in the data)
  gad   : c copies of each of p,q1,q2  (x_p disjoint from x_e, q1 = 3 of e + 2 of p, q2 = rest; u_e+u_p=u_q1+u_q2)
  gadf  : c DIFFERENT gadgets (fresh p each), 3c rows
  gads  : one p and c distinct (q1, q2) splits of e + p
  g6f   : c distinct 6-row gadgets, u_e + u_p1 + u_p2 = u_q1 + u_q2 + u_q3 (no 2-vs-2 relation)
  gadx<G>, gadp<r> : G gadgets with c copies each; c copies of q1, q2 and r*c copies of p
  sil   : c same-label rows sharing 4 features with e  (aims at e silent = honest no-op)
gad with c > 1, dup, gadx and gadp contain exact duplicate rows; gad1, gadf, gads and g6f do not.
Build: cc -O2 -o mc mc.c && cc -O2 -o mc2 mc2.c
Usage: python3 -I random_model_a.py n k seed strategy c ntargets T [E mode]
  (E epochs; mode 0 = carried over, mode 1 = E independent audits; SAVEDS=file appends the datasets)
Output: one JSON line of means over the targets; verified forgeries are appended to adump_<tag>.txt."""
import sys, random, subprocess, os, json, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen import data, write
n, k, sd = map(int, sys.argv[1:4]); strat = sys.argv[4]; c = int(sys.argv[5]); nt = int(sys.argv[6]); T = int(sys.argv[7])
E = int(sys.argv[8]) if len(sys.argv) > 8 else 0; MODE = int(sys.argv[9]) if len(sys.argv) > 9 else 0
X, Y, wt = data(n, k, 5, sd)
lab = lambda Tt: 1 if sum(wt[j] for j in Tt) >= 0 else -1
rg = random.Random(sd * 7 + c + sum(map(ord, strat)))
rows = set(zip(X, Y))
targets = random.Random(sd + 99).sample(range(n), nt)
tag = f"A_{strat}{c}_{n}_{k}_{sd}" + (f"_E{E}m{MODE}" if E else "")
res = []
def gadget(e):
    for _ in range(20000):
        P = tuple(sorted(rg.sample([f for f in range(k) if f not in X[e]], 5)))
        if lab(P) != Y[e] or (P, Y[e]) in rows: continue
        a = rg.sample(list(X[e]), 3); b = rg.sample(list(P), 2)
        q1 = tuple(sorted(a + b)); q2 = tuple(sorted(set(X[e]) - set(a) | set(P) - set(b)))
        if lab(q1) != Y[e] or lab(q2) != Y[e] or (q1, Y[e]) in rows or (q2, Y[e]) in rows: continue
        return [P, q1, q2]
    return None
def fresh(rs, used):
    return all((r, Y[0]*0 + yy) not in used for r, yy in rs)
def gad6(e, used):
    for _ in range(20000):
        rest = [f for f in range(k) if f not in X[e]]
        if len(rest) < 10: return None
        sel = rg.sample(rest, 10); P1 = tuple(sorted(sel[:5])); P2 = tuple(sorted(sel[5:]))
        allf = list(X[e]) + sel; rg.shuffle(allf)
        Q = [tuple(sorted(allf[0:5])), tuple(sorted(allf[5:10])), tuple(sorted(allf[10:15]))]
        rowsn = [P1, P2] + Q
        if any(set(q) in (set(X[e]), set(P1), set(P2)) for q in Q): continue
        if any(lab(r) != Y[e] or (r, Y[e]) in used for r in rowsn) or len(set(rowsn)) < 5: continue
        return rowsn
    return None
for e in targets:
    add = []
    if strat == 'dup': add = [X[e]] * c
    elif strat == 'gad':
        g = gadget(e); add = g * c if g else []
    elif strat == 'gadf':                    # c distinct gadgets, no row repeated (legal under duplicate ban)
        used = set(rows)
        for _ in range(c):
            for _t in range(50):
                g = gadget(e)
                if g and all((r, Y[e]) not in used for r in g) and len(set(g)) == 3:
                    add += g; used |= {(r, Y[e]) for r in g}; break
    elif strat == 'gads':                    # one p, c distinct (q1,q2) splits of e+p (legal)
        g = gadget(e)
        if g:
            P = g[0]; add = [P]; seen = {P}
            splits = [(a, b) for a in itertools.combinations(X[e], 3) for b in itertools.combinations(P, 2)]
            rg.shuffle(splits)
            for a, b in splits:
                q1 = tuple(sorted(a + b)); q2 = tuple(sorted(set(X[e]) - set(a) | set(P) - set(b)))
                if lab(q1) != Y[e] or lab(q2) != Y[e] or (q1, Y[e]) in rows or (q2, Y[e]) in rows or q1 in seen or q2 in seen: continue
                add += [q1, q2]; seen |= {q1, q2}
                if len(add) >= 1 + 2 * c: break
    elif strat == 'g6f':                     # c distinct 6-row gadgets (q1+q2+q3 = e+p1+p2), legal
        used = set(rows)
        for _ in range(c):
            g = gad6(e, used)
            if g: add += g; used |= {(r, Y[e]) for r in g}
    elif strat.startswith('gadx'):          # gadx<G>: G different gadgets, each with c copies
        for _ in range(int(strat[4:])):
            g = gadget(e)
            if g: add += g * c
    elif strat.startswith('gadp'):          # gadp<r>: c copies of q1,q2 and r*c copies of p
        g = gadget(e)
        if g: add = [g[0]] * (c * int(strat[4:])) + [g[1], g[2]] * c
    elif strat == 'sil':
        cand = []
        for drop in X[e]:
            for f in range(k):
                if f in X[e]: continue
                r = tuple(sorted(set(X[e]) - {drop} | {f}))
                if lab(r) == Y[e] and (r, Y[e]) not in rows: cand.append(r)
        rg.shuffle(cand); add = cand[:c]
    if not add: res.append(dict(e=e, skipped=True)); continue
    XX = X + add; YY = Y + [Y[e]] * len(add)
    fin = f"tmp_{tag}.in"; write(fin, XX, YY, k, [e])
    dump = f"adump_{tag}.txt"
    legal = len(set(zip(XX, YY))) == len(XX)
    if os.environ.get('SAVEDS'):
        with open(os.environ['SAVEDS'], 'a') as f: f.write(json.dumps(dict(e=e, n=n, k=k, seed=sd, strat=strat, c=c, X=XX, Y=YY)) + "\n")
    cmd = ["./mc", str(T), str(e * 31 + sd), "3", dump + ".part"] if not E else ["./mc2", str(T), str(e * 31 + sd), "3", dump + ".part", str(E), str(MODE)]
    out = subprocess.run(cmd, stdin=open(fin), capture_output=True, text=True).stdout.split()
    with open(dump + ".part") as f: dl = f.read()
    with open(dump, "a") as f:
        for line in dl.splitlines(): f.write(json.dumps(dict(X=XX, Y=YY, k=k, line=line, E=E, mode=MODE)) + "\n")
    v = list(map(float, out))
    res.append(dict(e=e, m=len(add), legal=legal, sil=v[1] / T, forg=v[2] / T, dif=v[3] / T, g10=v[4] / max(v[5], 1), g100=v[6] / max(v[7], 1), g1000=v[8] / max(v[9], 1)))
os.remove(f"tmp_{tag}.in"); os.remove(dump + ".part")
ok = [r for r in res if not r.get('skipped')]
avg = lambda key: sum(r[key] for r in ok) / max(len(ok), 1)
print(json.dumps(dict(n=n, k=k, seed=sd, strat=strat, c=c, E=E, mode=MODE, legal_all=all(r['legal'] for r in ok), rows_min=min(r['m'] for r in ok) if ok else 0, targets=len(ok), rows_added=ok[0]['m'] if ok else 0,
      p_silent=round(avg('sil'), 5), p_forged=round(avg('forg'), 6), p_differs=round(avg('dif'), 5),
      p_forged_given_update=round(avg('forg') / max(1 - avg('sil'), 1e-12), 6),
      grind10=round(avg('g10'), 4), grind100=round(avg('g100'), 4), grind1000=round(avg('g1000'), 4),
      min_forg=min(r['forg'] for r in ok) if ok else None, max_forg=max(r['forg'] for r in ok) if ok else None)))
