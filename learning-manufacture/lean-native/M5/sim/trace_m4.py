import sys, time, math
from gadsim import *
exec(open('m4setup.py').read())
G = Gadget(n, m, [Pxa], S, D, mode='nom', seed=1)
o = G.N.idx[('o',0)]
for k, les in enumerate(honest(n, x), 1):
    c = G.cells[o]; L0 = len(c.log)
    bad = G.lesson(les)
    print(k, les, 'b_O=%.3f'%c.b, 'dz_O=', [round(c.y[4+s]-G.z0[o][s],4) for s in range(3)], 'bad', [b[:2] for b in bad][:4], flush=True)
    for e in c.log[L0:]:
        if e[1] in ('FIRE','SLOW','REOPEN','PULSE') or e[1] in ('MARK','ERROR','READY'):
            print('    %.4f %s %s'%(e[0]-G.T+30, e[1], e[2]))
