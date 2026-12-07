"""Sweep driver: for each (config, delta) climb the n ladder, 5 instances per point (seeds 0-4),
4 parallel workers, cap TL s per run; stop climbing when median time at a point > STOP s
or any run timed out in >= 3 of 5.  Appends JSON lines to results.jsonl."""
import subprocess, json, sys, statistics
from concurrent.futures import ThreadPoolExecutor
TL, STOP = 600, 100
LADDER = [40, 60, 80, 100, 120, 140, 160, 200, 250, 300, 400]
cfgs = sys.argv[1].split(','); deltas = [float(d) for d in sys.argv[2].split(',')]
NMIN = int(sys.argv[3]) if len(sys.argv) > 3 else 0      # resume: skip ladder points below NMIN
NMAX = int(sys.argv[4]) if len(sys.argv) > 4 else 10**9  # optional ladder cap
def run(args):
    try:
        out = subprocess.run([sys.executable, 'run1.py', *map(str, args), str(TL)], capture_output=True, text=True, timeout=TL + 30)
        return json.loads(out.stdout.strip().splitlines()[-1])
    except subprocess.TimeoutExpired:   # CMS time_limit is only checked at restarts; hard kill
        return dict(cfg=args[0], n=args[1], delta=args[2], seed=args[3], time=float(TL + 30), answer='TIMEOUT', conflicts=None)
with ThreadPoolExecutor(4) as ex:
    for delta in deltas:
        for cfg in cfgs:
            for n in [k for k in LADDER if NMIN <= k <= NMAX]:
                rs = list(ex.map(run, [(cfg, n, delta, s) for s in range(5)]))
                with open('results.jsonl', 'a') as f:
                    for r in rs: f.write(json.dumps(r) + '\n')
                med = statistics.median(r['time'] for r in rs)
                nto = sum(r['answer'] == 'TIMEOUT' for r in rs)
                print(cfg, delta, n, 'median %.2f' % med, 'TO', nto, [r['answer'] for r in rs], flush=True)
                if med > STOP or nto >= 3: break
