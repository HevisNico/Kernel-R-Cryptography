import sys, time, json
from gadsim import *
def Pxa(y): return (dec(y,0)^dec(y,1)^dec(y,2)^(dec(y,3)&dec(y,4)))
def m4delay(name, les):
    k = name[0]
    if k in ('rL','rC','rW'): return 0.0
    if k == 'dP': return 43/50
    if k == 'oE': return 7/10
    if k == 'ubP': return 3/25
    return 1/50
D = dict(or_gain=3.9, saturate=False, b0=0.08, delay=m4delay)
n, m = 6, 1; S = [[0,1,2,3,4]]; x = [1,0,1,1,0,1]
