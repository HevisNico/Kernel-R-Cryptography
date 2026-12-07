import time, sys
from sim2 import *
te=float(sys.argv[1]); P=sys.argv[2] if len(sys.argv)>2 else 'xa'
t0=time.time()
x=[1,0,1,1,0,1]
r=run(dict(S=[0,1,2,3,4],P=P,mode='nom',seed=1,hist=honest(6,x),dz=dict(te=te)))
print(te,P,'%.0fs'%(time.time()-t0)); print(r['maxb']); print(r['maxlate'])
for e in r['events'][:20]: print(e)
