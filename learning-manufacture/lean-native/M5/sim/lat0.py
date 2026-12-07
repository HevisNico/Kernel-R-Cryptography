import math
a=math.log(4);k=0.5
def h(t): return a/(a-k)*(math.exp(-k*t)-math.exp(-a*t))
def lat(G,lev,q0=0.1):
  f=lambda t:0.1+(q0-0.1)*math.exp(-k*t)+G*h(t)-lev
  if f(1)<0: return None
  lo,hi=0.0,1.0
  for _ in range(60):
    m=(lo+hi)/2
    if f(m)>=0: hi=m
    else: lo=m
  return hi
for G in [3.988,4.012,8.024,7.976,12.036,1.2*1.816,1.2*1.828,2.4*1.828,1.78,2.61,1.816,1.828]:
  print(G, lat(G,1.003), lat(G,0.997,0.1001))
