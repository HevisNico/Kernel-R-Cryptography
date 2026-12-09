"""Driver. One JSON line per key.
Usage: python3 run.py ATTACK c_list n_list reps out.jsonl [workers] [radius]
ATTACK: lp      plain LP (random objective), lived cover returned exactly?, fraction of fractional coordinates
        fix     LP + iterated fixing, modes 'ones' and 'max' (no backtracking)
        centre  analytic-centre decimation (8 random vertices + Newton per round, fix the argmax)
        probe   LP probing: remove every triple whose fixing to 1 makes the residual LP infeasible, to a fixed
                point, then the plain LP on the surviving triples
        sa1     Sherali-Adams level 1 (full if radius omitted, else pairs within distance radius);
                env SA_METHOD (highs-ipm | highs-ds) and SA_TLIM (seconds) select the solver and its time limit
Keys (n, c, i), i = 0..reps-1, are the keys of natural/unique-hard-window/ (same generator, same seeds).
Every cover returned is checked as an exact cover of W and compared with the lived cover P."""
import sys, os, json, time
import numpy as np
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lib import key, plain_lp, fix_round, sa1, probe, verdict, frac, check, seed_of


def one(args):
    attack, n, c, i, radius = args
    I, les, isP = key(n, c, i); w = I.w
    rng = np.random.default_rng(seed_of(n, c, i) + 17)
    out = dict(attack=attack, n=n, c=c, i=i, N=w, M=len(les), decoys=int(len(les) - isP.sum()))
    t0 = time.time()
    if attack == 'lp':
        x = plain_lp(les, w, rng); hit, fr = verdict(x, isP)
        out.update(hit=hit, frac=round(fr, 5), xP=round(float(x[isP].mean()), 4),
                   ones_on_P=int(((x > 1 - 1e-6) & isP).sum()), ones_off_P=int(((x > 1 - 1e-6) & ~isP).sum()))
    elif attack in ('fix', 'centre'):
        modes = ('ones', 'max') if attack == 'fix' else ('centre',)
        for mode in modes:
            t = time.time(); ch, s = fix_round(les, w, rng, mode)
            cover = ch is not None and check(les, w, ch)
            out[mode] = dict(cover=bool(cover), lived=bool(cover and set(ch) == set(np.where(isP)[0].tolist())),
                             solves=s, t=round(time.time() - t, 2))
    elif attack == 'probe':
        x, removed, rounds, solves = probe(les, w, rng); hit, fr = verdict(x, isP)
        cover = x is not None and not frac(x).any() and check(les, w, np.where(x > 0.5)[0].tolist())
        out.update(hit=hit, cover=bool(cover), frac=round(fr, 5), removed=removed, rounds=rounds, solves=solves)
        if x is not None: out['xP'] = round(float(x[isP].mean()), 4)
    elif attack == 'sa1':
        x, info = sa1(les, w, rng, radius, method=os.environ.get('SA_METHOD', 'highs-ipm'),
                      time_limit=float(os.environ.get('SA_TLIM', '3600')))
        hit, fr = verdict(x, isP)
        out.update(radius=radius, method=os.environ.get('SA_METHOD', 'highs-ipm'), hit=hit, frac=round(fr, 5), **info)
        if x is not None: out['xP'] = round(float(x[isP].mean()), 4)
    out['t'] = round(time.time() - t0, 2)
    return out


if __name__ == '__main__':
    attack = sys.argv[1]
    cs = [float(v) for v in sys.argv[2].split(',')]; ns = [int(v) for v in sys.argv[3].split(',')]
    reps = int(sys.argv[4]); outp = sys.argv[5]
    workers = int(sys.argv[6]) if len(sys.argv) > 6 else 3
    radius = int(sys.argv[7]) if len(sys.argv) > 7 and sys.argv[7] != 'full' else None
    done = set()
    if os.path.exists(outp):   # resume: skip keys already in the output file
        for l in open(outp):
            r = json.loads(l); done.add((r['attack'], r['n'], r['c'], r['i'], r.get('radius')))
    jobs = [(attack, n, c, i, radius) for c in cs for n in ns for i in range(reps)
            if (attack, n, c, i, radius if attack == 'sa1' else None) not in done]
    with Pool(workers) as pool, open(outp, 'a') as f:
        for r in pool.imap_unordered(one, jobs):
            f.write(json.dumps(r) + '\n'); f.flush()
            print(json.dumps(r), flush=True)
