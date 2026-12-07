"""usage: gd_run.py r n delta seed H nodelimit -> JSON line (G&D tree with linear propagation)"""
import sys, json, subprocess, time
from gen import gen
r, n, d, seed, H, NL = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), sys.argv[5], sys.argv[6]
S, y = gen(n, d, seed, r)
inp = f"{n} {len(S)} {r}\n" + "\n".join(f"{yj} " + " ".join(map(str, Sj)) for Sj, yj in zip(S, y))
t = time.time(); out = subprocess.run(['./gdtree', H, NL], input=inp, capture_output=True, text=True).stdout.split()
print(json.dumps(dict(r=r, n=n, delta=d, seed=seed, H=int(H), answer=out[0], nodes=int(out[1]), leaves=int(out[2]), time=time.time()-t)))
