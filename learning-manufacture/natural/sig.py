from sim import *
import random, statistics as st
rng=random.Random(5)
for c in [3,4,5]:
    L,P,W=inst(3000,c*3000,rng);E=HW(L,W);Ps=set(P)
    deg={v:0 for v in W}
    for t in E:
        for v in t: deg[v]+=1
    def spread(t): d=[deg[v] for v in t]; return max(d)-min(d)
    def mean(t): return sum(deg[v] for v in t)/3
    a=[spread(t) for t in E if t in Ps]; b=[spread(t) for t in E if t not in Ps]
    am=[mean(t) for t in E if t in Ps]; bm=[mean(t) for t in E if t not in Ps]
    # simple classifier: score = -spread; AUC
    import itertools
    sa=sorted(a); sb=sorted(b)
    import bisect
    auc=sum(bisect.bisect_left(sb,x)+0.5*(bisect.bisect_right(sb,x)-bisect.bisect_left(sb,x)) for x in sa)/(len(sa)*len(sb))
    print(c,"spread P %.2f nonP %.2f  meandeg P %.2f nonP %.2f  AUC(nonP spread > P spread)=%.3f"%(st.mean(a),st.mean(b),st.mean(am),st.mean(bm),1-auc))
