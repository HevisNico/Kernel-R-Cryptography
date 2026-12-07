"""G&D tree sweep: r in {2,3}, delta in {1.5,2,3}, seeds 0-4, heuristic H=1, node limit NL; climb n until
>=3/5 hit the limit.  Appends to gd.jsonl."""
import subprocess, json, sys, statistics
NL = 10_000_000
LAD = {3: [16, 20, 24, 28, 32, 36, 40, 44, 48], 2: [20, 25, 30, 35, 40, 45, 50, 55, 60, 70]}
for r in [int(x) for x in sys.argv[1].split(',')]:
    for d in [float(x) for x in sys.argv[2].split(',')]:
        for n in LAD[r]:
            res = []
            for s in range(5):
                out = subprocess.run([sys.executable, 'gd_run.py', str(r), str(n), str(d), str(s), '1', str(NL)], capture_output=True, text=True).stdout
                res.append(json.loads(out)); open('gd.jsonl', 'a').write(out)
            lim = sum(x['answer'] == 'LIMIT' for x in res)
            print(r, d, n, 'median nodes', statistics.median(x['nodes'] for x in res), [x['answer'] for x in res], flush=True)
            if lim >= 3: break
