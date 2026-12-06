"""Exact cover counts of W (DLX, large cap/time) to measure growth with n where complete counting is still feasible.
Usage: python3 count.py n_list c_list reps cap tlim out.jsonl"""
import sys, json, os
from multiprocessing import Pool
from plural import make, greedy, dlx_count

def run(args):
    n, c, seed, cap, tlim = args
    rng, L, masks = make(n, c, seed)
    order = list(range(len(L))); rng.shuffle(order)
    W, P = greedy(masks, order)
    import subprocess, time
    t0 = time.time()
    # count only (do not keep solutions): reuse dlx binary but discard lines
    covers, complete = dlx_count(W, L, masks, n, cap, tlim)
    oth = [Q for Q in covers if Q != P]
    return dict(n=n, c=c, seed=seed, W=bin(W).count('1'), covers=len(set(covers) | {P}), complete=complete,
                P_found=P in covers, mind=(len(P) - max(len(Q & P) for Q in oth)) if oth else None, t=round(time.time() - t0, 1))

if __name__ == '__main__':
    ns = [int(x) for x in sys.argv[1].split(',')]; cs = [float(x) for x in sys.argv[2].split(',')]
    reps, cap, tlim, outf = int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5]), sys.argv[6]
    jobs = [(n, c, 31 * n + 1013 * int(10 * c) + 99991 * i, cap, tlim) for n in ns for c in cs for i in range(reps)]
    with Pool(min(4, os.cpu_count())) as pool, open(outf, 'a') as f:
        for r in pool.imap_unordered(run, jobs):
            f.write(json.dumps(r) + '\n'); f.flush()
