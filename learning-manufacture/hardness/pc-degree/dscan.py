import mydrv, driver, sys, json
from math import comb
for n in map(int,sys.argv[2:]):
  for delta in map(float,sys.argv[1].split(',')):
    res=[]
    for t in range(3):
        S,y,x=mydrv.planted(n,delta,5_000_000+1000*n+10*t+int(100*delta))
        pol=driver.axioms(S,y,driver.xorand,2)
        r=driver.run_pc(2,n,3,pol,3_000_000)
        N=int(r['N']); res.append((int(r['pivdeg'].split(',')[1]), N-int(r['rank']), int(r['rounds'])))
    print(n,delta,int(round(delta*n)),res,flush=True)
