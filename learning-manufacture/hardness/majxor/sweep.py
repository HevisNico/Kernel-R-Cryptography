"""Sweep driver (adapted from parity-solvers/sweep.py): for each (r, delta, cfg) climb the n ladder,
5 instances (seeds 0-4), W parallel workers, cap TL s; stop when median > STOP s or >=3/5 time out.
usage: sweep.py cfgs rs deltas [W]   -> appends to results.jsonl"""
import subprocess, json, sys, statistics
from concurrent.futures import ThreadPoolExecutor
TL, STOP = 150, 20
LADDER = {2: [40, 60, 80, 100, 120, 140, 160, 200, 250, 300], 3: [20, 25, 30, 35, 40, 45, 50, 60, 70, 80, 100]}
cfgs = sys.argv[1].split(','); rs = [int(x) for x in sys.argv[2].split(',')]
deltas = [float(d) for d in sys.argv[3].split(',')]; W = int(sys.argv[4]) if len(sys.argv) > 4 else 3
def run(args):
    try:
        out = subprocess.run([sys.executable, 'run1.py', *map(str, args), str(TL)], capture_output=True, text=True, timeout=TL + 30)
        return json.loads(out.stdout.strip().splitlines()[-1])
    except Exception:
        return dict(cfg=args[0], r=args[1], n=args[2], delta=args[3], seed=args[4], time=float(TL + 30), answer='TIMEOUT', conflicts=None)
with ThreadPoolExecutor(W) as ex:
    for r in rs:
        for delta in deltas:
            for cfg in cfgs:
                for n in LADDER[r]:
                    res = list(ex.map(run, [(cfg, r, n, delta, s) for s in range(5)]))
                    with open('results.jsonl', 'a') as f:
                        for x in res: f.write(json.dumps(x) + '\n')
                    med = statistics.median(x['time'] for x in res)
                    nto = sum(x['answer'] == 'TIMEOUT' for x in res)
                    print(cfg, r, delta, n, 'median %.2f' % med, 'TO', nto, [x['answer'] for x in res], flush=True)
                    if med > STOP or nto >= 3: break
