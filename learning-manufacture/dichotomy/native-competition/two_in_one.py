import sys, math, numpy as np
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "read-at-entry"))
from cell import *
z0 = [math.log(.3), math.log(4), math.log(.3)]
for d in [0.05,0.2,0.5,1.0,2.0,4.0,8.0,10.0,10.5,11.0,11.5,12.0,12.5,13.0,14.0,20.0]:
    c = Cell(list(z0)); c.deliver(1, 1.0); c.deliver(0, 1.0+d); c.deliver(2, 1.0+d); c.quiesce()
    dz = np.round((c.z - np.array(z0))/0.6, 4); db = round((c.b-B0)/0.1, 4)
    print(d, "fires", len(c.fires), "dz", dz, "db_doses", db)
