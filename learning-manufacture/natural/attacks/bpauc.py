from bp import *; from feat import auc
for ratio in [3,4,5]:
  for n in [120,240,360]:
    a=[];its=[]
    for s in range(6):
        I=Inst(n,ratio*n,7000+100*ratio+n+s)
        B=BP(I.les,I.w); lm,it=B.run(np.ones(I.m,bool),None,iters=500)
        a.append(auc(lm,I.isP)); its.append(it)
    print(ratio,n,'BP AUC',round(np.mean(a),3),'iters',its,flush=True)
