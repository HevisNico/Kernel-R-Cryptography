"""Greedy-restart attack on keys grown by learning: rerun random sequential packing restricted to lessons inside W
with fresh random orders; success = it covers W exactly. Estimate success probability vs n and c."""
import sys, random
from greedy import instance
rng=random.Random(12)
for c in (4.0,5.0):
    for n in (60,90,120,180,240):
        succ=0; tries=0; insts=6; T=20000
        for _ in range(insts):
            W,inside,P=instance(n,int(c*n),rng); Ws=set(W)
            for t in range(T):
                order=inside[:]; rng.shuffle(order); used=set()
                for L in order:
                    if not (set(L)&used): used|=set(L)
                tries+=1
                if used==Ws: succ+=1
        print(f"c={c} n={n}: greedy-restart success {succ}/{tries} = {succ/tries:.2e}",flush=True)
