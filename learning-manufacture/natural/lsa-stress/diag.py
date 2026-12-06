import numpy as np, sys
from common import Inst, auc
from sp import Solver
for c in [3,3.5,4,4.5,5]:
  for n in [200,400]:
    I=Inst(n,c,5)
    S=Solver(I); S.reset()
    for ns in [False,True]:
      eta,Wp,Wm,W0=S.sp(iters=2000,rng=np.random.default_rng(1),nostar=ns)
      print(c,n,'nostar',ns,'conv',S.sp_conv,S.sp_it,'W0',W0.mean().round(3),'auc',round(auc(Wp-Wm,I.isP),3),'Sigma/port',round(S.complexity/I.w,4),'sumWp/(w/3)',(Wp.sum()/(I.w/3)).round(2),flush=True)
