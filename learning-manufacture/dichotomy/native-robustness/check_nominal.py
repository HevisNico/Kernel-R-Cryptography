# reproduce cell.py exactly at nominal
import sys, math, time, numpy as np
import pathlib
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / 'read-at-entry'))
import cell as C0
from pcell import *
P = nominal()
for z, S, sk in [([math.log(.3), math.log(1.2), math.log(.3)], [0], 0), ([math.log(4)]*3, [0,1,2], 0.01), ([math.log(.3), math.log(4), math.log(.3)], [1], 0)]:
    t0=time.time()
    a = C0.Cell(list(z)); b = Cell(P, list(z))
    for j,i in enumerate(S): a.deliver(i, 1.0+j*sk); b.deliver(i, 1.0+j*sk)
    a.quiesce(); b.quiesce()
    print(a.fires, b.fires, a.z-b.z, a.b-b.b, a.t, b.t, time.time()-t0)
