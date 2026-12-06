"""Knuth's random-probe estimator of the number of exact covers of W (unbiased for Z), used where DLX enumeration
was capped. Each probe descends the Algorithm-X tree (min-candidate column), choosing a uniform random row;
estimate = product of branching factors (0 on a dead end).  Usage: python3 knuth.py probes [n c i ...]"""
import sys, json, glob, math, random
import numpy as np
from b2lib import make, greedy

def knuth(W, L, masks, probes, rng):
    inside = [m for m in masks if m & W == m]
    by_port = {}
    for m in inside:
        x = m
        while x:
            b = x & -x; by_port.setdefault(b, []).append(m); x ^= b
    est = []
    for _ in range(probes):
        rem = W; prod = 1.0
        while rem:
            best = None; bc = None
            x = rem
            while x:
                b = x & -x; x ^= b
                cand = [m for m in by_port.get(b, ()) if m & rem == m]
                if best is None or len(cand) < len(bc):
                    best, bc = b, cand
                    if len(cand) <= 1: break
            if not bc: prod = 0.0; break
            prod *= len(bc); rem ^= rng.choice(bc)
        est.append(prod)
    est = np.array(est)
    return est.mean(), est.std() / math.sqrt(probes)

if __name__ == '__main__':
    probes = int(sys.argv[1]); out = sys.argv[2]; which = sys.argv[3]  # 'capped' or 'validate'
    recs = [json.loads(l) for f in glob.glob('res/r_*.jsonl') for l in open(f)]
    if which == 'capped':
        recs = sorted([d for d in recs if not d['complete']], key=lambda d: (d['n'], d['c'], d['i']))
        sh, nsh = int(sys.argv[4]), int(sys.argv[5]); recs = recs[sh::nsh]
        done = {(json.loads(l)['n'], json.loads(l)['c'], json.loads(l)['i']) for f in glob.glob('knuth_capped_*.jsonl') for l in open(f)}
        recs = [d for d in recs if (d['n'], d['c'], d['i']) not in done]
    else: recs = [d for d in recs if d['complete'] and d['Z'] >= 1000][:int(sys.argv[4])]
    with open(out, 'a') as fo:
        for d in recs:
            rng0, L, masks, order = make(d['n'], d['c'], d['seed']); W, P = greedy(masks, order)
            mu, se = knuth(W, L, masks, probes, random.Random(d['seed'] + 5))
            r = dict(probes=probes, n=d['n'], c=d['c'], i=d['i'], Z_enum=d['Z'], complete=d['complete'], Zhat=mu, Zhat_se=se)
            fo.write(json.dumps(r) + "\n"); fo.flush(); print(r, flush=True)
