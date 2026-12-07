# Exact-ish constants of the native cell in the M4 device box (eps = 0.3%), as functions of b.
import math
from functools import lru_cache
a=math.log(4); k=0.5; EPS=0.003
def h(t):
  if t<=0: return 0.0
  if t<=1: return a/(a-k)*(math.exp(-k*t)-math.exp(-a*t))
  return h(1)*math.exp(-k*(t-1))
@lru_cache(maxsize=None)
def lat(G,lev,q0):
  f=lambda t:0.1+(q0-0.1)*math.exp(-k*t)+G*h(t)-lev
  if f(1)<0: return None
  lo,hi=0.0,1.0
  for _ in range(70):
    m=(lo+hi)/2
    if f(m)>=0: hi=m
    else: lo=m
  return hi
def Llo(Gmax): return lat(round(Gmax,9),1-EPS,0.1+1e-4)   # earliest FIRE for drive <= Gmax
def Lhi(Gmin): return lat(round(Gmin,9),1+EPS,0.1)        # latest FIRE for drive >= Gmin
# aux timing after a pulse arrival (box: inputGain, rates +-0.3%; mark=1, silent=4/5 exact;
# error 2/25 +-0.3%, auxReady 1/200 +-0.3%)
rm=1/40; Mnom=(1-rm)/h(1/50)
Lm=math.log(5/4)/(1/50); Ls=math.log(8)/(53/50); Le=a/(3/20)
def mark_entry(M,m0):
  f=lambda t: rm+(m0-rm)*math.exp(-k*t)+M*h(t)-1
  lo,hi=0.0,0.2
  for _ in range(70):
    mm=(lo+hi)/2
    if f(mm)>=0: hi=mm
    else: lo=mm
  return hi
ME_max=mark_entry(Mnom*(1-EPS),rm-1e-5); ME_min=mark_entry(Mnom*(1+EPS),rm+1e-5)
MD_max=math.log(1/0.8)/(Lm*(1-EPS)); MD_min=math.log(1/0.8)/(Lm*(1+EPS))
SIL_max=math.log(0.8/(0.08*(1-EPS)))/(Ls*(1-EPS)); SIL_min=math.log(0.8/(0.08*(1+EPS)))/(Ls*(1+EPS))
ERR_max=math.log(0.08*(1+EPS)/(0.005*(1-EPS)))/(Le*(1-EPS))
MARKEND_max=ME_max+MD_max                 # knock window closes
ERRSTART_min=ME_min+MD_min+SIL_min        # early pulses: ERROR must start after FIRE
ERREND_max=ME_max+MD_max+SIL_max+ERR_max  # late pulses: ERROR must end before reopen
FAST_min=math.log((1-EPS)/0.25)/a; FAST_max=math.log((1+EPS)/0.25)/a
def prot_min(b): return FAST_min+math.log(2.5)/b
def lamL(b): return prot_min(b)-ERREND_max          # learning (uncapped) late allowance after FIRE
def tail_u0(Glate):   # min delay from arrival to reopen so the remaining tail cannot refire
  lo,hi=0.0,1.0
  def peak(u0):
    # q from 0.1 at reopen, driven by the tail of a pulse that started u0 before
    best=0; q=0.1; dt=1e-3; t=0.0
    while t<1-u0+3:
      s=u0+t; p=a*math.exp(-a*s) if s<1 else 0.0
      q+=dt*(k*(0.1-q)+Glate*p); t+=dt; best=max(best,q)
    return best
  for _ in range(30):
    m=(lo+hi)/2
    if peak(m)<1-EPS-1e-3: hi=m
    else: lo=m
  return hi
KNOCK_max=(1-0.8)/2   # whole MARK under protection, exact (mark=1, silent=4/5 exact)
if __name__=='__main__':
  print('mark entry',ME_min,ME_max,'mark dur',MD_min,MD_max)
  print('MARKEND_max',MARKEND_max,'ERRSTART_min',ERRSTART_min,'ERREND_max',ERREND_max)
  print('FAST',FAST_min,FAST_max)
  for b in [0.08,0.1,0.18,0.28,0.38,0.48,0.58,0.68,0.78,0.88,0.98,1.1]:
    print('b=%.2f prot_min=%.4f lamL=%.4f'%(b,prot_min(b),lamL(b)))
  for G in [4.012,8.024]:
    u=tail_u0(G); print('OR at cap, late drive',G,'u0*',u,'lamOR(1.1)',prot_min(1.1)-u)
