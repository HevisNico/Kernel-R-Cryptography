import json, sys
from collections import Counter, defaultdict
def load(f):
    rows=[json.loads(l) for l in open(f)]
    return rows
order=['e_t1C1_s2','e_t1C1_s4','b1_t2C2_dose2iffzero','a_t2C2','x_t2C3','b2_t2C2_fixeddose12','b3_t2C2_freedose12','c_t3C3','d_t3C2_sat','d_t4C2_sat']
def table(f):
    rows=load(f); by=defaultdict(list)
    for r in rows: by[r['name']].append(r)
    print(f"| rule | n | k | inst | inst w/ unreachable static sol. of a genuine g | genuine g / inst | unreachable static sols (total) | min-circuit size of those (hist) | closed-form mismatches |")
    print("|---|---|---|---|---|---|---|---|---|")
    for nm in order:
        for r in sorted(by[nm],key=lambda r:(r['n'],r['k'])):
            res=r['res']; nb=sum(1 for d in res if d['badrel']>0)
            mch=Counter()
            # per-instance max over bad of min circuit
            for d in res:
                if d['badrel']>0: mch[d['maxmc']]+=1
            cm=[d['closedmism'] for d in res]; cms='n/a' if min(cm)<0 else str(sum(cm))
            print(f"| {nm} | {r['n']} | {r['k']} | {len(res)} | {nb} | {sum(d['ngen'] for d in res)/len(res):.0f} | {sum(d['badrel'] for d in res)} | {dict(sorted(mch.items()))} | {cms} |")
table(sys.argv[1])
