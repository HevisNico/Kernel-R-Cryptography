# Task 3c: minimal resolution width by width-bounded saturation with subsumption (wsat.c), larger n, both families.
import os, sys, random, subprocess, time, json
from common import *
from cover import Cover
from kappa_cegar import kappa1
def width(n, C, wmax, TO):
    cls = natural_cnf(n, C); m = len(C); d0 = max(len(c) for c in cls)
    inp = f"{m} {len(cls)} {d0} {wmax} 30000000\n" + "\n".join(" ".join(map(str, c)) + " 0" for c in cls) + "\n"
    try: out = subprocess.run([os.path.join(os.path.dirname(os.path.abspath(__file__)), 'wsat')], input=inp, capture_output=True, text=True, timeout=TO).stdout.strip().split('\n')
    except subprocess.TimeoutExpired as e:
        out = (e.stdout.decode() if e.stdout else '').strip().split('\n') + ['TIMEOUT']
    return out
if __name__ == '__main__':
    n, d, K, seed, fam = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    wmax = int(sys.argv[6]); TO = float(sys.argv[7]); dok = len(sys.argv) > 8 and sys.argv[8] == 'k'
    rng = random.Random(seed); got = 0
    while got < K:
        C = regular(n, d, rng)
        if fam == 'girth':
            C, ok = girth_switch(n, d, C, 3, rng, 20000)
            if not ok: C, ok = girth_switch(n, d, C, 2, rng, 20000)
        if not filters_ok(n, C) or Cover(n, C).coverable(range(n)) is not None: continue
        got += 1; t = time.time(); out = width(n, C, wmax, TO); tw = time.time() - t
        ref = [l for l in out if 'REFUTED' in l]
        w = int(ref[0].split()[0][2:]) if ref else None
        rec = dict(n=n, d=d, fam=fam, girth=berge_girth(n, C, 3), width=w, log=out, wtime=round(tw, 1))
        if dok: rec['kappa1'] = kappa1(n, C, rng, 60)[0]
        print(json.dumps(rec), flush=True)
