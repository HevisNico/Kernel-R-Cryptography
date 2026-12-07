import sys, os, random, subprocess
import driver
HERE=os.path.dirname(os.path.abspath(__file__))
def run128(p,n,d,polys,chunk=0,mode="pc"):
    lines=[f"{p} {n} {d} 100000000 {chunk}", str(len(polys))]
    for t in polys:
        parts=[str(len(t))]
        for c,mk in t:
            vs=[i for i in range(mk.bit_length()) if mk>>i&1]
            parts.append(f"{c} {len(vs)} "+" ".join(map(str,vs)))
        lines.append(" ".join(parts))
    args=[os.path.join(HERE,"pc128")]+(["ns"] if mode=="ns" else [])
    out=subprocess.run(args,input="\n".join(lines)+"\n",capture_output=True,text=True).stdout.strip()
    return dict(kv.split("=") for kv in out.split())
def planted(n,delta,seed,pred="xorand"):
    Q=driver.PREDS[pred]; m=int(round(delta*n)); rng=random.Random(seed)
    S=[rng.sample(range(n),5) for _ in range(m)]; x=[rng.randrange(2) for _ in range(n)]
    y=[Q([x[v] for v in Sj]) for Sj in S]
    return S,y,x
