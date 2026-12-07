"""Feed tau instances to ./pdt (exact parity decision tree depth); also report the
ordinary (variable-query) decision tree depth bound n and the G&D-style upper bound."""
import sys, subprocess, json
from gen import gen
n, delta, seed = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3])
S, y = gen(n, delta, seed)
inp = f"{n} {len(S)}\n" + "".join(" ".join(map(str, s)) + f" {b}\n" for s, b in zip(S, y))
res = {}
for mode in ('parity', 'var'):
  out = subprocess.run(['./pdt'] + (['var'] if mode == 'var' else []), input=inp, capture_output=True, text=True, timeout=int(sys.argv[4]) if len(sys.argv) > 4 else 3600)
  res[mode] = out.stdout.strip()
print(json.dumps(dict(n=n, delta=delta, seed=seed, **res)))
