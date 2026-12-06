"""Tables from res_*.jsonl."""
import json, glob, statistics as st
from collections import defaultdict
if __name__ == '__main__':
    g = defaultdict(list)
    for fn in sorted(glob.glob('res_*.jsonl')):
        for l in open(fn): d = json.loads(l); g[(d['n'], d['c'])].append(d)
    def q(v, p):
        v = sorted(v); return v[min(len(v) - 1, int(p * len(v)))]
    print("| n | c | inst | |W| med | covers med [min,max] (lower bound if capped/timeout) | #inst covers>1 | #inst capped@1000 | #DLX complete | maximal/covers | min dist to P med | local swap<=3 | mean overlap other/P |")
    print("|---|---|---|---|---|---|---|---|---|---|---|---|")
    for k in sorted(g):
        v = g[k]; cov = [d['covers'] for d in v]
        mx = sum(d['maximal'] for d in v); tot = sum(cov)
        md = [d['mind'] for d in v if d.get('mind') is not None]
        ov = [d['ovl'] for d in v if d.get('ovl') is not None]
        print(f"| {k[0]} | {k[1]} | {len(v)} | {st.median(d['W'] for d in v)} | {st.median(cov)} [{min(cov)},{max(cov)}] | "
              f"{sum(c > 1 for c in cov)} | {sum(c >= 1000 for c in cov)} | {sum(d['complete'] for d in v)} | {mx}/{tot} | "
              f"{st.median(md) if md else '-'} | {sum(d['swap'] is not None for d in v)} | {st.mean(ov):.2f} |" if ov else
              f"| {k[0]} | {k[1]} | {len(v)} | {st.median(d['W'] for d in v)} | {st.median(cov)} [{min(cov)},{max(cov)}] | "
              f"{sum(c > 1 for c in cov)} | {sum(c >= 1000 for c in cov)} | {sum(d['complete'] for d in v)} | {mx}/{tot} | - | {sum(d['swap'] is not None for d in v)} | - |")
    print()
    print("| n | c | any cover from scratch: solved, median s | 2nd cover given P (no hint): solved / UNSAT / timeout, median s | 2nd cover given P (phase=P): solved / UNSAT / timeout, median s |")
    print("|---|---|---|---|---|")
    for k in sorted(g):
        v = g[k]
        def cnt(key):
            return (sum(d[key + '_res'] is True for d in v), sum(d[key + '_res'] is False for d in v), sum(d[key + '_res'] is None for d in v),
                    st.median(d[key + '_t'] for d in v))
        a = cnt('any'); b = cnt('sec'); c = cnt('sech')
        print(f"| {k[0]} | {k[1]} | {a[0]}/{len(v)} (timeout {a[2]}), {a[3]:.2f} | {b[0]}/{b[1]}/{b[2]}, {b[3]:.2f} | {c[0]}/{c[1]}/{c[2]}, {c[3]:.2f} |")
    print()
    print("| n | c | orders per inst | total re-lives | same W | same W & P'!=P | P(same |W|) mean | sd(|W|) |")
    print("|---|---|---|---|---|---|---|---|")
    for k in sorted(g):
        v = g[k]; M = v[0]['M']
        print(f"| {k[0]} | {k[1]} | {M} | {M * len(v)} | {sum(d['sameW'] for d in v)} | {sum(d['sameW_diffP'] for d in v)} | "
              f"{st.mean(d['sameSize'] / M for d in v):.3f} | {st.mean(d['Wsd'] for d in v):.2f} |")
