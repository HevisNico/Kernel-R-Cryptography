import sys, time, json, random
from gadsim import *
def Pxa(y): return (dec(y,0)^dec(y,1)^dec(y,2)^(dec(y,3)&dec(y,4)))
W=0.02
TE={'pair':2.45,'E':2.45,'F':2.45}
TD={'E':0.80,'R':0.0}
UBP=2*W+0.195
def newdelay(name, les):
    k = name[0]; lt = les[0] if isinstance(les, tuple) else les
    if k in ('rL','rC','rW'): return 0.0
    if k == 'dP': return TD[lt]
    if k == 'oE': return TE[lt]
    if k == 'ubP': return UBP
    if k == 'tK': return TK
    return W
TK=1.2
def make(clock=False, b0=0.08):
    return dict(or_gain=4.0, saturate=True, b0=b0, delay=newdelay, clock=clock)
if __name__ == '__main__':
    mode = sys.argv[1] if len(sys.argv) > 1 else 'nom'
    n, m = 6, 1; S = [[0,1,2,3,4]]; x = [1,0,1,1,0,1]
    G = Gadget(n, m, [Pxa], S, make(), mode=mode, seed=1)
    t0=time.time()
    for les in honest(n, x):
        bad = G.lesson(les)
        print(les, 'bad:', bad[:4], len(bad), 'b_O=%.3f' % G.cells[G.N.idx[('o',0)]].b, '%.0fs'%(time.time()-t0), flush=True)
    json.dump(G.log, open('log_new_%s.json' % mode, 'w'), default=str)
