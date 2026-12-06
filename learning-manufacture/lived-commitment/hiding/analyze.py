import math
import json, glob, numpy as np, collections
R = collections.defaultdict(list)
for f in glob.glob('res/r_*.jsonl'):
    for ln in open(f): d = json.loads(ln); R[(d['n'], d['c'])].append(d)
keys = sorted(R)
def A(k, f): return np.array([f(d) for d in R[k]], float)
print("### Table 1: covers and entropies (bits). H_inf, H under greedy-order posterior; log2 Z = uniform-over-covers entropy")
print("| n | c | inst | complete | \\|W\\| med | \\|P\\| med | Z med [min,max] | Z=1 | log2Z mean | H∞ mean | H mean | log2Z−H∞ mean [max] | H∞/\\|W\\| mean (med) | H/\\|W\\| | log2Z/\\|W\\| | H∞/n |")
print("|"+"---|"*16)
for k in keys:
    W = A(k, lambda d: d['W']); Z = A(k, lambda d: d['Z']); hi = A(k, lambda d: d['Hinf']); h = A(k, lambda d: d['H']); lz = A(k, lambda d: d['logZ'])
    comp = int(A(k, lambda d: d['complete']).sum())
    print(f"| {k[0]} | {k[1]} | {len(W)} | {comp} | {np.median(W):.0f} | {np.median(A(k,lambda d:d['m'])):.0f} | {np.median(Z):.0f} [{Z.min():.0f},{Z.max():.0f}] | {int((Z==1).sum())} | {lz.mean():.2f} | {hi.mean():.2f} | {h.mean():.2f} | {(lz-hi).mean():.2f} [{(lz-hi).max():.2f}] | {(hi/W).mean():.3f} ({np.median(hi/W):.3f}) | {(h/W).mean():.3f} | {(lz/W).mean():.3f} | {(hi/k[0]).mean():.3f} |")
print("\n### Table 2: backbone and marginals (P = lived packing)")
print("| n | c | backbone frac mean | inst with backbone=1 | P-lessons greedy marg>0.9 | P-lessons greedy marg<0.1 | P-lessons uniform marg>0.9 | mean greedy marg of P-lessons | lessons in some cover (mean) | of which greedy marg>0.9 / <0.1 | spread of ln Pr_order over covers med [max] | log2(1/Pr[P_lived\\|W]) − H∞ med |")
print("|"+"---|"*12)
for k in keys:
    bb = A(k, lambda d: d['backbone'])
    print(f"| {k[0]} | {k[1]} | {bb.mean():.3f} | {int((bb==1).sum())} | {A(k,lambda d:d['gmarg_P_gt09']).mean():.3f} | {A(k,lambda d:d['gmarg_P_lt01']).mean():.3f} | {A(k,lambda d:d['umarg_P_gt09']).mean():.3f} | {A(k,lambda d:d['gmarg_P_mean']).mean():.3f} | {A(k,lambda d:d['n_lessons_used']).mean():.1f} | {A(k,lambda d:d['gmarg_all_gt09']).mean():.1f} / {A(k,lambda d:d['gmarg_all_lt01_used']).mean():.1f} | {np.median(A(k,lambda d:d['spread_nats'])):.2f} [{A(k,lambda d:d['spread_nats']).max():.2f}] | {np.median(A(k,lambda d:d['lived_surprise']-d['Hinf'])):.2f} |")
print("\n### Table 3: parity bias |Pr[h(P)=1 | W] − 1/2|, h = XOR of public random lesson bits over P (32 independent hashes per instance)")
print("| n | c | greedy: hash0 med | hash0 90th pct | hash0 max | mean over 32 hashes | inst with hash0 bias<0.05 | uniform: hash0 med | mean over 32 | inst with Z=1 (bias 0.5) |")
print("|"+"---|"*10)
for k in keys:
    g = A(k, lambda d: d['gbias0']); u = A(k, lambda d: d['ubias0']); Z = A(k, lambda d: d['Z'])
    print(f"| {k[0]} | {k[1]} | {np.median(g):.3f} | {np.percentile(g,90):.3f} | {g.max():.3f} | {A(k,lambda d:d['gbias_mean']).mean():.3f} | {int((g<0.05).sum())}/{len(g)} | {np.median(u):.3f} | {A(k,lambda d:d['ubias_mean']).mean():.3f} | {int((Z==1).sum())} |")
print("\n### Table 4: trend of H∞/|W| (mean over instances) by c across n")
cs = sorted({k[1] for k in keys}); ns = sorted({k[0] for k in keys})
print("| c | " + " | ".join(f"n={n}" for n in ns) + " |"); print("|"+"---|"*(len(ns)+1))
for c in cs:
    print(f"| {c} | " + " | ".join((f"{np.mean([d['Hinf']/d['W'] for d in R[(n,c)]]):.3f}" if (n,c) in R else "-") for n in ns) + " |")
print("\n(log2Z/|W| for comparison)")
for c in cs:
    print(f"| {c} | " + " | ".join((f"{np.mean([d['logZ']/d['W'] for d in R[(n,c)]]):.3f}" if (n,c) in R else "-") for n in ns) + " |")
print("\n(backbone fraction mean)")
for c in cs:
    print(f"| {c} | " + " | ".join((f"{np.mean([d['backbone'] for d in R[(n,c)]]):.3f}" if (n,c) in R else "-") for n in ns) + " |")
print("\n(method / timing) ")
for k in keys:
    print(k, collections.Counter(d['method'] for d in R[k]), "tenum med", np.median(A(k,lambda d:d['tenum'])), "tw med", np.median(A(k,lambda d:d['tw'])))

print("\n### Table 5: slope of H∞ and log2 Z against |W| (OLS over instances with complete enumeration), bits per port of W")
phi = {3.5: None, 4.0: 0.032, 4.5: 0.075, 5.0: 0.115, 6.0: None}
print("| c | n range | inst | slope dH∞/d|W| | slope dlog2Z/d|W| | first-moment φ*/ln2 (RESULTS M2) | mean gap log2Z−H∞ by n |")
print("|---|---|---|---|---|---|---|")
for c in cs:
    for lo in (45, 60):
        ds = [d for n in ns if n >= lo for d in R.get((n, c), []) if d['complete']]
        if len(ds) < 10: continue
        x = np.array([d['W'] for d in ds], float)
        sl = lambda y: np.polyfit(x, np.array(y, float), 1)[0]
        gaps = " ".join(f"{n}:{np.mean([d['logZ']-d['Hinf'] for d in R[(n,c)] if d['complete']]):.2f}" for n in ns if (n,c) in R and any(d['complete'] for d in R[(n,c)]))
        ns_used = sorted({d['n'] for d in ds})
        print(f"| {c} | {ns_used[0]}–{ns_used[-1]} | {len(ds)} | {sl([d['Hinf'] for d in ds]):.3f} | {sl([d['logZ'] for d in ds]):.3f} | {phi[c]/np.log(2) if phi[c] else float('nan'):.3f} | {gaps} |")

print("\n### Table 6: cells with capped enumeration — Knuth random-probe estimate of Z (5,000 probes; 20,000 for the first two) and the implied H∞")
K = {}
for f in glob.glob('knuth_capped_*.jsonl'):
    for ln in open(f): d = json.loads(ln); K[(d['n'], d['c'], d['i'])] = d
print("| n | c | capped inst | log2 Z_enum mean (capped inst) | log2 Ẑ_Knuth mean (capped inst) | rel. s.e. of Ẑ med | H∞/\\|W\\| as measured (all inst) | H∞/\\|W\\| with Ẑ for capped inst: log2 Ẑ − (log2 Z_enum − H∞_enum) |")
print("|"+"---|"*8)
for k in keys:
    cap = [d for d in R[k] if not d['complete']]
    if not cap: continue
    have = [d for d in cap if (d['n'], d['c'], d['i']) in K]
    if not have: continue
    lze = np.mean([d['logZ'] for d in have]); lzk = np.mean([math.log2(max(K[(d['n'],d['c'],d['i'])]['Zhat'], d['Z'])) for d in have])
    rse = np.median([K[(d['n'],d['c'],d['i'])]['Zhat_se']/K[(d['n'],d['c'],d['i'])]['Zhat'] if K[(d['n'],d['c'],d['i'])]['Zhat']>0 else float('nan') for d in have])
    est = []
    for d in R[k]:
        kk = (d['n'], d['c'], d['i'])
        if not d['complete'] and kk in K:
            est.append((math.log2(max(K[kk]['Zhat'], d['Z'])) - (d['logZ'] - d['Hinf'])) / d['W'])
        else: est.append(d['Hinf'] / d['W'])
    print(f"| {k[0]} | {k[1]} | {len(cap)} ({len(have)} probed) | {lze:.2f} | {lzk:.2f} | {rse:.2f} | {np.mean([d['Hinf']/d['W'] for d in R[k]]):.3f} | {np.mean(est):.3f} |")
