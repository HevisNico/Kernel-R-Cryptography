# bit-for-bit comparison pcell (parametrised) vs kernel-r-cryptography read-at-entry/cell.py (reference)
import os, sys, math, importlib.util, numpy as np
spec = importlib.util.spec_from_file_location('refcell', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'dichotomy', 'read-at-entry', 'cell.py'))
ref = importlib.util.module_from_spec(spec); spec.loader.exec_module(ref)
import pcell
def run(mk, b, dels, T=30):
    c = mk(b); 
    for t, s in dels: c.deliver(s, t)
    c.quiesce(); c.run_to(T); return c
z = [math.log(1.2), math.log(1.2), math.log(1.2*math.exp(0.6))]
P = pcell.nominal()
cases = [(0.48, [(0.7,2),(2.05,0),(2.05,1)]), (0.08, [(0.7,2),(2.05,0),(2.05,1)]), (1.1,[(0.7,2),(1.9,0),(2.3,1)]), (0.28,[(0.0,0),(0.0,1)])]
for b, dels in cases:
    A = run(lambda b: ref.Cell(z, b=b), b, dels); B = run(lambda b: pcell.Cell(P, z, b=b), b, dels)
    same = np.array_equal(A.y, B.y) and [l[:2] for l in A.log] == [l[:2] for l in B.log]
    print('b0=%.2f'%b, 'bitwise-equal' if same else 'DIFF', 'max|dy|=%.3g'%np.max(np.abs(A.y-B.y)), 'fires', A.fires, 'b->%.6f'%A.b, 'dz', A.z - np.array(z))
