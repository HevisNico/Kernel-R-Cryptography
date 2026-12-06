import numpy as np
from bsf import Instance
from satenc import solve
ok=0
for seed in range(20):
    for q,E in [(1.0,1),(0.5,2)]:
        inst=Instance(N=30,P=12,m=10,theta=5,delta=1,q=q,epochs=E,seed=seed)
        inst.plant(np.random.default_rng(1000+seed))
        r=solve(inst)
        assert r['res']
        Jr=inst.run(r['seq']); assert (Jr==inst.Jf).all(), seed
        # check UNSAT when Jf perturbed to unreachable? flip a synapse covered by nothing? 
        ok+=1
print("ok",ok, r)
