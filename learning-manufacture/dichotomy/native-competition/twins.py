import sys, math, numpy as np
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "read-at-entry"))
from cell import *
z0 = [math.log(.3), math.log(4), math.log(.3)]
# single "own" pulse vs own pulse + twin's pulse (port 0) at offset d: fire date and final state
c = Cell(list(z0)); c.deliver(1, 1.0); c.quiesce(); base = (c.fires[0]-1, c.z.copy(), c.b, c.y[0])
print("alone: lat %.5f b %.4f" % (base[0], base[2]))
for d in [-0.3,-0.1,-0.05,0.0,0.05,0.1,0.13,0.15]:
    c = Cell(list(z0)); c.deliver(1, 1.0); c.deliver(0, 1.0+d); c.quiesce()
    print("d=%5.2f lat %.5f  dlat %+.5f  dz %s  db %.4f  q_end %.6f" % (d, c.fires[0]-1, c.fires[0]-1-base[0],
          np.round((c.z-np.array(z0))/0.6,4), (c.b-B0)/0.1, c.y[0]))
