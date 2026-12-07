import sys; sys.path.insert(0,'.')
from boolprops import *
from collections import Counter
import random
L=[int(l,16) for l in open('stifle5.txt')]
random.seed(1); S=random.sample(L,3000)
C=Counter(); ex={}
for tt in S:
    f=tt_list(tt,5)
    key=(degree(f,5),immunity(f,5),round(max_corr(f,5,1),3),round(max_corr(f,5,2),3))
    C[key]+=1; ex.setdefault(key,tt)
for k,v in sorted(C.items(),key=lambda z:-z[1]): print(k,v,hex(ex[k]))
