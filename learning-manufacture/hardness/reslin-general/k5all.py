"""All 97,536 2-stifled (= Forcing3) 5-ary predicates: distribution of max |correlation| with a single
input and with a linear form of weight <= 2 (Walsh), and of algebraic degree."""
import numpy as np
from collections import Counter
L=np.array([int(l,16) for l in open('stifle5.txt')],dtype=np.uint64)
X=np.arange(32)
F=((L[:,None]>>X[None,:].astype(np.uint64))&np.uint64(1)).astype(np.int64)   # (N,32)
sign=1-2*F
H=np.array([[(-1)**bin(a&x).count('1') for x in range(32)] for a in range(32)])
W=sign@H.T                                                                     # Walsh (N,32)
w1=[a for a in range(32) if bin(a).count('1')==1]; w2=[a for a in range(32) if bin(a).count('1')==2]
c1=np.abs(W[:,w1]).max(1)/32; c2=np.abs(W[:,w1+w2]).max(1)/32
print('count',len(L),'balanced',int((W[:,0]==0).sum()))
print('max single-input correlation:',sorted(Counter(np.round(c1,3)).items()))
print('max weight<=2 correlation:',sorted(Counter(np.round(c2,3)).items()))
