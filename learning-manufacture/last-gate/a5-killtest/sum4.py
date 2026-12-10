import json, glob, collections, statistics as st
for f in sorted(glob.glob('logs/e4_*.jsonl')):
    rows=[json.loads(l) for l in open(f)]
    g=collections.defaultdict(list)
    for r in rows: g[r['n']].append(r)
    print(f.split('/')[-1])
    for n in sorted(g):
        L=g[n]
        print('  n=%d inst=%d CDCL-refuted-random %d/%d med conf %s med time %.2f | vote acc %.3f | walk ok %d/%d med steps %s (= %.2f n)'%(
            n,len(L),sum(1 for r in L if r['cdcl_random'] is False),len(L),st.median(r['conf_random'] for r in L),st.median(r['cdcl_time'] for r in L),
            st.mean(r['vote_acc'] for r in L),sum(r['walk_ok'] for r in L),len(L),st.median(r['walk_steps'] for r in L),st.median(r['walk_steps'] for r in L)/n))
