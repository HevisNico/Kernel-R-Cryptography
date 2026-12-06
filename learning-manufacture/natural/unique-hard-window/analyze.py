import json, math, glob, sys, numpy as np
from collections import defaultdict
A = [json.loads(l) for f in sorted(glob.glob('A_*.jsonl')) for l in open(f)]
D = [json.loads(l) for f in glob.glob('D_*.jsonl') for l in open(f)]
B = [json.loads(l) for l in open('B_sat.jsonl')]
def med(x): return float(np.median(x)) if len(x) else float('nan')
print("## Stage A (message passing, uniqueness by DLX, first moment)\n")
print("| c | n | inst | mean N=|W| | delta | UP core | DLX: 2nd cover / unique certified / undecided | sum_i E[Z_i] (planted, cfg) | median E[Z_i] | BP AUC | top-|P| recall | BP-dec: inst solved (runs ok/total) | SP-dec: inst solved (runs ok/total) | any dec solved | found cover != P |")
print("|"+"---|"*15)
g = defaultdict(list)
for o in A: g[(o['c'], o['n'])].append(o)
for (c, n) in sorted(g):
    L = g[(c, n)]
    sec = sum(o.get('dlx_second', False) for o in L); cert = sum(o.get('dlx_complete', False) and not o.get('dlx_second') for o in L)
    und = len(L) - sec - cert
    ez = sum(math.exp(o['lnEZ_ann']) for o in L); ezc = sum(math.exp(o['lnEZ_cfg']) for o in L)
    bpi = sum(o['bp_succ'] > 0 for o in L); spi = sum(o['sp_succ'] > 0 for o in L)
    anyd = sum(o['bp_succ'] > 0 or o['sp_succ'] > 0 for o in L)
    print(f"| {c} | {n} | {len(L)} | {np.mean([o['N'] for o in L]):.0f} | {np.mean([o['delta'] for o in L]):.3f} | {np.mean([o['up_core'] for o in L]):.3f} | {sec} / {cert} / {und} | {ez:.3g}, {ezc:.3g} | {np.median([math.exp(o['lnEZ_ann']) for o in L]):.3g} | {np.mean([o['auc_bp'] for o in L]):.3f} | {np.mean([o['top_recall'] for o in L]):.3f} | {bpi} ({sum(o['bp_succ'] for o in L)}/{sum(o['bp_runs'] for o in L)}) | {spi} ({sum(o['sp_succ'] for o in L)}/{sum(o['sp_runs'] for o in L)}) | {anyd}/{len(L)} | {sum(o['dec_found_other'] for o in L)} |")
print("\n## Stage B (CaDiCaL 1.5.3, sorted curriculum, 400k-conflict budget) + uniqueness\n")
print("| c | n | inst | mean N | solved | median conflicts | found = P | 2nd cover exists | unique certified | undecided | blocked-search: SAT/UNSAT/unknown |")
print("|"+"---|"*11)
g = defaultdict(list)
for o in B: g[(o['c'], o['n'])].append(o)
fits = defaultdict(list)
for (c, n) in sorted(g):
    L = g[(c, n)]
    conf = [o['sat_conf'] if o['sat_res'] else 10**9 for o in L]; m = med(conf)
    solved = sum(bool(o['sat_res']) for o in L)
    ms = f"{m:.0f}" if m <= 400005 else ">400k"
    if m <= 400005 and len(L) >= 10: fits[c].append((n, np.mean([o['N'] for o in L]), m))
    nu = sum(o['unique'] is False for o in L); uc = sum(o['unique'] is True for o in L); ud = sum(o['unique'] is None for o in L)
    bl = [o.get('blk_res', 'x') for o in L if 'blk_res' in o]
    print(f"| {c} | {n} | {len(L)} | {np.mean([o['N'] for o in L]):.0f} | {solved}/{len(L)} | {ms} | {sum(bool(o.get('sat_isP')) for o in L)} | {nu} | {uc} | {ud} | {sum(x is True for x in bl)}/{sum(x is False for x in bl)}/{sum(x is None for x in bl)} |")
# add plain-SAT medians at larger n from stage C / C2 (same generator & seeds, sorted curriculum)
import os
for fn in ['C_hyb.jsonl', 'C2_sat.jsonl']:
    if not os.path.exists(fn): continue
    gg = defaultdict(list)
    for o in map(json.loads, open(fn)):
        if 'plain_res' in o: gg[(o['c'], o['n'])].append(o)
    for (c, n), L in gg.items():
        if len(L) < 10: continue
        v = [o['plain_conf'] if o['plain_res'] else 10**9 for o in L]; m = np.median(v)
        print(f"(extra plain SAT) c={c} n={n}: solved {sum(bool(o['plain_res']) for o in L)}/{len(L)}, median {m:.0f}, all found = P: {all(o.get('plain_isP', True) for o in L if o['plain_res'])}")
        if m < 10**8: fits[c].append((n, np.mean([o['N'] for o in L]), m))
for c in fits: fits[c].sort()
print("\n## Growth fits of median conflicts (uncensored medians only)\n")
print("| c | points (n: median) | exp fit: bits per port of W | R2 exp | power fit exponent (in n) | R2 power | preferred |")
print("|---|---|---|---|---|---|---|")
for c in sorted(fits):
    F = fits[c]
    if len(F) < 3: print(f"| {c} | {', '.join(f'{n}: {m:.0f}' for n, N, m in F)} | too few points | | | | |"); continue
    n = np.array([f[0] for f in F], float); N = np.array([f[1] for f in F]); y = np.log2([max(f[2], 1) for f in F])
    def r2(x, y):
        p = np.polyfit(x, y, 1); res = y - np.polyval(p, x); return p, 1 - res.var() / y.var()
    pe, re = r2(N, y); pp, rp = r2(np.log2(n), y)
    print(f"| {c} | {', '.join(f'{int(a)}: {f[2]:.0f}' for a, f in zip(n, F))} | {pe[0]:.4f} | {re:.3f} | {pp[0]:.2f} | {rp:.3f} | {'exp' if re > rp else 'power'} |")

print("\n## BP-decimation, pooled (stage A + bulk stage D; 8 BP restarts per instance)\n")
print("| c | n | inst | inst solved by BP-dec | runs ok/total | inst solved by BP- or SP-dec | 95% upper bound on per-instance success (if 0) | BP AUC | cover != P found |")
print("|---|---|---|---|---|---|---|---|---|")
g = defaultdict(list)
for o in A + D: g[(o['c'], o['n'])].append(o)
for (c, n) in sorted(g):
    L = g[(c, n)]; k = len(L); b = sum(o['bp_succ'] > 0 for o in L); a = sum(o['bp_succ'] > 0 or o['sp_succ'] > 0 for o in L)
    ub = f"{1-0.05**(1/k):.3f}" if a == 0 else ""
    print(f"| {c} | {n} | {k} | {b} | {sum(o['bp_succ'] for o in L)}/{sum(o['bp_runs'] for o in L)} | {a} | {ub} | {np.mean([o['auc_bp'] for o in L]):.3f} | {sum(o['dec_found_other'] for o in L)} |")
import os
if os.path.exists('C_hyb.jsonl'):
    C = [json.loads(l) for l in open('C_hyb.jsonl')]
    print("\n## Stage C: plain vs BP-phase-guided CaDiCaL (sorted curriculum, 400k budget)\n")
    print("| c | n | inst | plain solved | plain median conf | BP-phase solved | BP-phase median conf | solutions = P |")
    print("|---|---|---|---|---|---|---|---|")
    g = defaultdict(list)
    for o in C: g[(o['c'], o['n'])].append(o)
    for (c, n) in sorted(g):
        L = g[(c, n)]
        def ms(tag):
            v = [o[tag+'_conf'] if o.get(tag+'_res') else 10**9 for o in L if tag+'_res' in o]
            if not v: return '-', '-'
            m = np.median(v); return f"{sum(bool(o.get(tag+'_res')) for o in L)}/{len(v)}", (f"{m:.0f}" if m <= 400005 else ">400k")
        p = ms('plain'); q = ms('bpph')
        isp = sum(bool(o.get('plain_isP')) + bool(o.get('bpph_isP')) for o in L)
        print(f"| {c} | {n} | {len(L)} | {p[0]} | {p[1]} | {q[0]} | {q[1]} | {isp} |")
