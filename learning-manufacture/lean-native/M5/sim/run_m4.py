import sys, time, json
from gadsim import *
def Pxa(y): return (dec(y,0)^dec(y,1)^dec(y,2)^(dec(y,3)&dec(y,4)))
def m4delay(name, les):
    k = name[0]
    if k in ('rL','rC','rW'): return 0.0
    if k == 'dP': return 43/50
    if k == 'oE': return 7/10
    if k == 'ubP': return 3/25
    return 1/50
D = dict(or_gain=3.9, saturate=False, b0=0.08, delay=m4delay)
n, m = 6, 1; S = [[0,1,2,3,4]]; x = [1,0,1,1,0,1]
mode = sys.argv[1] if len(sys.argv) > 1 else 'nom'
G = Gadget(n, m, [Pxa], S, D, mode=mode, seed=1)
hist = honest(n, x)
t0 = time.time()
for les in hist:
    bad = G.lesson(les)
    bO = G.cells[G.N.idx[('o',0)]].b
    print(les, 'bad:', bad[:6], len(bad), 'b_O=%.3f' % bO, 'maxb=%.3f' % max(c.b for c in G.cells), '%.0fs' % (time.time()-t0), flush=True)
json.dump(G.log, open('log_m4_%s.json' % mode, 'w'), default=str)
