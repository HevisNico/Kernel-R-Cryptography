"""Event-exact failures just beyond each ceiling, at constructed devices."""
import math, numpy as np
from pcell import perturb, Cell
from ana import Gstar, dose
from validate2 import cellP
from sim2 import corner_device, temp_run
from race_cert import RACES, AUX
from comp import design
# race R at 6%: min-silent-margin device, lesson {0,2} at birth
for name, e in (('R', 0.06), ('F', 0.09)):
    R = RACES[name]; P0 = cellP(R['g0'], R['C'], AUX)
    for kind in ('sil', 'fire'):
        P = perturb(P0, corner_device(e, P0, kind, [0, 1, 2])); z0 = [math.log(P['g0'][i]) for i in range(3)]
        c = Cell(P, list(z0)); c.deliver(0, 1.0); c.deliver(2, 1.0); c.quiesce(); f1 = len(c.fires)
        c.deliver(1, 41.0); c.deliver(2, 41.0); c.quiesce(); f2 = len(c.fires) - f1
        print(f"race {name} at +-{e*100:.0f}%, constructed {kind} device: lesson 02 fires={f1} (race needs 0), then 12 fires={f2} (race needs 1); "
              f"dose units {np.round((c.z-np.array(z0))/[dose(P,i) for i in range(3)],3)}")
# composition flag cell at 8.3% and 10%: min-silent device fires at birth (Theorem A)
for e in (0.083, 0.1):
    D = design(e)    # weights re-optimised at e (silent margin exactly MU at the corner)
    P0 = cellP([D['g0F']]*3, [D['CF']]*3, D['auxF'])
    P = perturb(P0, corner_device(e, P0, 'fire', [0])); z0 = [math.log(P['g0'][i]) for i in range(3)]
    zd = list(z0); zd[0] = min(z0[0] + dose(P, 0), math.log(P['C'][0]))
    c = Cell(P, zd); c.deliver(0, 1.0); c.quiesce()
    print(f"composition at +-{e*100:.1f}% (g0 at the silent edge): flag F after its dose, min-fire device: fires={len(c.fires)} (needs 1); G/G* = {math.exp(zd[0])/Gstar(P):.4f}")
# temporal at 11.5%: device with m_mark(1-e) < m_silent(1+e) on ports 1,2 -> no knock
from temporal import tuned
from law import gstar_range
e = 0.115; D = tuned(0.108, 0.005); D['gA'] = 1.5*gstar_range(e)[1]/(1-e); D['eps'] = e; D['tp'] = 123.855
ep = {('m_mark', 1): -e, ('m_silent', 1): e, ('m_mark', 2): -e, ('m_silent', 2): e}
try:
    r = temp_run((ep, D, 'beyond 1/9'))
    print(f"temporal at +-11.5%, device with m_mark(1-e) < m_silent(1+e): a->b db/knock-nominal: {r['ab']['db_over_knock']}, probe fires {r['ab']['probe_fires']} (race needs 2); b->a probe fires {r['ba']['probe_fires']}")
except Exception as ex:
    print("temporal beyond 1/9:", ex)
