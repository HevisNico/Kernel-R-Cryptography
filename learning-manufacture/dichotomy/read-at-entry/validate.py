import math, numpy as np
from cell import *
# V1: subthreshold pulse port0 -> whole ERROR in READY, dz=0.6
c=Cell([math.log(.3),math.log(1.2),math.log(.3)]); c.deliver(0,1.0); c.quiesce()
print("V1 fires",c.fires,"dz",c.z-np.log([.3,1.2,.3]),"db",c.b-B0)
for s in c.sections: print("  ",s)
# V2: fire with port1 strong (g=4), then pulse on port2 during SLOW -> MARK protected
c=Cell([math.log(.3),math.log(4),math.log(.3)]); c.deliver(1,1.0); c.deliver(2,4.0); c.quiesce()
print("V2 fires",c.fires,"dz",c.z-np.log([.3,4,.3]),"db",c.b-B0, "minE",c.minE)
for s in c.sections: print("  ",s)
for l in c.log: print("  ",l)
