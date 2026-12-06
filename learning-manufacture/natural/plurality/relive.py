"""(c) at small n where it is measurable: fixed curriculum, first life -> (P, W).  Re-live M fresh random orders;
estimate P(W' = W) and P(P' != P | W' = W).  Also the number of exact covers of W (complete DLX count) for context.
Usage: python3 relive.py n_list c_list reps M out.jsonl"""
import sys, json, os, random
from multiprocessing import Pool
from plural import make, greedy, dlx_count

def run(args):
    n, c, seed, M = args
    rng, L, masks = make(n, c, seed)
    order = list(range(len(L))); rng.shuffle(order)
    W, P = greedy(masks, order)
    covers, complete = dlx_count(W, L, masks, n, 100000, 30)
    same = diff = 0; distinctP = set()
    for _ in range(M):
        rng.shuffle(order)
        W2, P2 = greedy(masks, order)
        if W2 == W:
            same += 1; distinctP.add(P2)
            if P2 != P: diff += 1
    return dict(n=n, c=c, seed=seed, W=bin(W).count('1'), covers=len(covers), complete=complete, M=M,
                sameW=same, sameW_diffP=diff, distinctP_seen=len(distinctP))

if __name__ == '__main__':
    ns = [int(x) for x in sys.argv[1].split(',')]; cs = [float(x) for x in sys.argv[2].split(',')]
    reps, M, outf = int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    jobs = [(n, c, 7 * n + 1009 * int(10 * c) + 100003 * i, M) for n in ns for c in cs for i in range(reps)]
    with Pool(min(4, os.cpu_count())) as pool, open(outf, 'a') as f:
        for r in pool.imap_unordered(run, jobs):
            f.write(json.dumps(r) + '\n'); f.flush()
