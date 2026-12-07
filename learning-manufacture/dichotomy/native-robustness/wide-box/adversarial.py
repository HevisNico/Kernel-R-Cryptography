"""Event-exact check at a constructed worst device: the silent singleton at minimum per-device margin
(g0 +eps, C +eps, q_fire -eps, r +eps, a +eps, kappa -eps) combined with the aux corner of earliest
ERROR onset (brute force over the 11 aux-relevant corners).  Tests that no late FIRE / partial z occurs."""
import sys, math, itertools, numpy as np
from pcell import perturb, Cell
from ana import aux_times, Gstar
from design import DESIGNS, learning_cell
name, e = sys.argv[1], float(sys.argv[2]); P0 = learning_cell(name)
best = None
names = [('M',0),('Lm',0),('Ls',0),('Le',0),('m_mark',0),('m_silent',0),('m_error',0),('m_ready',0)]
for s in itertools.product([-1, 1], repeat=len(names)):
    ep = {k: si*e for k, si in zip(names, s)}
    ep.update({('a',None): e, ('kappa',None): -e, ('q_fire',None): -e, ('r',None): e, ('g0',0): e, ('C',0): e, ('rm',None): e})
    P = perturb(P0, ep); es = aux_times(P, 0)[2]
    if best is None or es < best[0]: best = (es, ep)
es, ep = best; P = perturb(P0, ep)
print(f"design {name} eps={e}: earliest ERROR onset {es:.4f}; silent margin G*/g0-1 = {Gstar(P)/P['g0'][0]-1:+.6f}")
for b in (0.07, P['bmax']):
    c = Cell(P, [math.log(P['g0'][i]) for i in range(3)], b=b); z0 = c.z.copy(); c.deliver(0, 1.0); c.quiesce()
    print(f"  b={b:.3f}: fires={len(c.fires)} dz/dose={np.round((c.z-z0)/(8*(P['m_error'][0]-P['m_ready'][0])),6)} db={c.b-b:.2e}")
