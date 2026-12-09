# Largest s such that every set of <= s lessons spans >= (2-delta)|F| ports (delta = 0.19), by MILP per size t.
import os
import sys, random
import numpy as np, highspy
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from reg import regular
def minN(n, C, t):
    h = highspy.Highs(); h.setOptionValue('output_flag', False); m = len(C)
    for j in range(m): h.addVar(0, 1)
    for v in range(n): h.addVar(0, 1)
    h.changeColsIntegrality(m + n, np.arange(m + n, dtype=np.int32), np.ones(m + n, dtype=np.uint8))
    h.changeColsCost(n, np.arange(m, m + n, dtype=np.int32), np.ones(n))
    for j, L in enumerate(C):
        for v in L: h.addRow(0, highspy.kHighsInf, 2, np.array([m + v, j], dtype=np.int32), np.array([1.0, -1.0]))
    h.addRow(t, t, m, np.arange(m, dtype=np.int32), np.ones(m)); h.run()
    return round(h.getInfo().objective_function_value)
if __name__ != "__main__": raise SystemExit
rng = random.Random(int(sys.argv[3]))
for _ in range(int(sys.argv[2])):
    n = int(sys.argv[1]); C = regular(n, 4, rng); s = None
    for t in range(2, len(C) + 1):
        if minN(n, C, t) < 1.81 * t: s = t - 1; break
    print(f'n={n} d=4: (2-0.19)-expansion holds up to s={s} lessons; hypothesis allows |S| <= s/5 = {s/5:.1f}', flush=True)
