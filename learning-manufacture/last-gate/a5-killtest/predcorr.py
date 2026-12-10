import numpy as np, sys, collections
P=np.fromfile(sys.argv[1],dtype=np.uint32).astype(np.int64)
pts=np.arange(32)
F=1-2*((P[:,None]>>pts)&1)  # N x 32
chars=np.array([[(-1)**bin(x&S).count('1') for x in range(32)] for S in range(32)])
W=F@chars.T  # N x 32
deg1=[1,2,4,8,16]; deg2=[S for S in range(32) if bin(S).count('1')==2]
m1=np.abs(W[:,deg1]).max(1); s1=(W[:,deg1]**2).sum(1); m2=np.abs(W[:,deg2]).max(1)
c=collections.Counter(zip(m1.tolist(),s1.tolist()))
for k,v in sorted(c.items()): print('max|W1|=%d sumW1^2=%d count=%d'%(k[0],k[1],v))
i=np.lexsort((s1,m1))[0]; print('best', hex(P[i]), 'W1=',W[i,deg1].tolist(),'W2max',m2[i])
maj=sum(1<<x for x in range(32) if bin(x).count('1')>=3)
j=np.where(P==maj)[0]; print('maj5 in list', len(j)>0, 'W1', W[j[0],deg1].tolist() if len(j) else None)
np.save('logs/best_pred.npy', np.array([P[i]]))
