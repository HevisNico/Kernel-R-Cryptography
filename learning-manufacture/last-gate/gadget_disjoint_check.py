import os
import random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gadget_check import *
random.seed(11)
bad = 0; nd = 0; ni = 0
for trial in range(24):
    VA = randrel(2, 1, 0.4); VB = randrel(2, 1, 0.4)
    if trial % 2 == 0:  # force disjoint A, B
        A = {y for y in range(4) if any(VA[(y, w)] for w in range(2))}
        for (y, w) in VB:
            if y in A: VB[(y, w)] = False
    A = {y for y in range(4) if any(VA[(y, w)] for w in range(2))}
    B = {y for y in range(4) if any(VB[(y, w)] for w in range(2))}
    if A & B: ni += 1
    else: nd += 1
    if not check(2, 1, VA, VB): bad += 1
print('N=2: disjoint', nd, 'intersecting', ni, 'bad', bad)
