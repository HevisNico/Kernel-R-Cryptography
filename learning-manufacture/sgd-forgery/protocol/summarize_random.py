"""Tables for the random-order runs.
  python3 -I summarize_random.py b bout_*.txt     model B (mc.c outputs bout_<n>_<k>_<seed>.txt): per instance
                                                  and per (n, k), draws, draws where e updates, forgeries
  python3 -I summarize_random.py a results/random_order_a.jsonl
                                                  model A (random_model_a.py lines): per (n, k, strategy, c,
                                                  epochs, mode), range over instances of the per-draw forgery
                                                  probability, of P(e silent) and of grinding success
                                                  (E = 0: one epoch with mc.c; E >= 1: mc2.c)"""
import sys, os, re, json, collections


def table_b(files):
    rows = []
    for f in files:
        n, k, sd = map(int, re.search(r'bout_(\d+)_(\d+)_(\d+)', os.path.basename(f)).groups())
        t = sil = forg = dif = 0
        for line in open(f):
            v = line.split()
            if len(v) < 4: continue
            t += 1; sil += int(v[1]); forg += int(v[2]); dif += int(v[3])
        rows.append((n, k, sd, t, sil + forg + dif, forg + dif, forg))
    rows.sort()
    print("n\tk\tseed\ttargets\tdraws\tdraws_e_updates\tforgeries")
    for r in rows: print("\t".join(map(str, r)))
    print("\nn\tk\tdraws_e_updates\tforgeries\tper_updating_draw")
    agg = collections.OrderedDict()
    for n, k, sd, t, d, u, f in rows:
        a = agg.setdefault((n, k), [0, 0]); a[0] += u; a[1] += f
    for (n, k), (u, f) in agg.items():
        print(f"{n}\t{k}\t{u}\t{f}\t{f / u:.2e}" if f else f"{n}\t{k}\t{u}\t0\t< {3 / u:.1e} (95 %)")


def table_a(path):
    g = collections.OrderedDict()
    for line in open(path):
        d = json.loads(line)
        key = (d['n'], d['k'], d['strat'], d['c'], d.get('E', 0), d.get('mode', 0))
        g.setdefault(key, []).append(d)
    print("n\tk\tstrategy\tc\tE\tmode\tinstances\tp_forged(min..max)\tp_silent\tgrind1000")
    for (n, k, st, c, E, m), L in sorted(g.items(), key=lambda kv: (kv[0][0], kv[0][2], kv[0][3], kv[0][4], kv[0][5], kv[0][1])):
        pf = [d['p_forged'] for d in L]; ps = [d['p_silent'] for d in L]; g3 = [d['grind1000'] for d in L]
        print(f"{n}\t{k}\t{st}\t{c}\t{E}\t{'indep' if m else 'seq'}\t{len(L)}\t{min(pf):.1e}..{max(pf):.1e}\t"
              f"{min(ps):.2f}..{max(ps):.2f}\t{min(g3):.3f}..{max(g3):.3f}")


if __name__ == "__main__":
    if sys.argv[1] == 'b': table_b(sys.argv[2:])
    else: table_a(sys.argv[2])
