import sys, math, numpy as np
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "read-at-entry"))
from cell import *
z0 = [math.log(.3), math.log(4), math.log(.3)]
def run(d):
    c = Cell(list(z0)); c.deliver(1, 1.0); c.deliver(0, 1.0+d); c.deliver(2, 1.0+d); c.quiesce()
    return np.round((c.z - np.array(z0))/0.6, 3), round((c.b-B0)/0.1, 3), len(c.fires), round(c.fires[0]-1,4)
tot=0; part=0
for lo,hi in [(0.0,0.25),(8.0,10.2),(12.3,13.2)]:
    for d in np.linspace(lo,hi,23):
        dz,db,nf,lat = run(d); tot+=1
        frac = any(abs(x-round(x))>1e-3 for x in list(dz)+[db])
        part+=frac
        print(round(d,3), dz, db, nf, lat, "PARTIAL" if frac else "")
print("partial", part, "of", tot)
