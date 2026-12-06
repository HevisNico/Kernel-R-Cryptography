import time, numpy as np, sys
from common import Inst, auc
from sp import Solver, decimate
n=int(sys.argv[1]); c=float(sys.argv[2])
for seed in range(3):
    I=Inst(n,c,seed); S=Solver(I); S.reset(); t=time.time(); ok=S.up(); 
    print('w',I.w,'m',I.m,'core',1-S.covered.mean(), time.time()-t)
    t=time.time(); r,lm=S.bp(iters=1000); print('auc',auc(lm,I.isP),time.time()-t)
    t=time.time(); print(decimate(I,'bp',0,seed,120), time.time()-t)
    t=time.time(); print(decimate(I,'sp',0,seed,120), time.time()-t)
