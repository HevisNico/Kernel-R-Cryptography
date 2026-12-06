import ast,statistics as st,collections
R=[ast.literal_eval(l) for l in open('taskB.log') if l.startswith('{')]
g=collections.defaultdict(list)
for r in R: g[(r['d'],r['n'])].append(r)
for k in sorted(g):
    v=g[k]; sp=[r for r in v if r['sp_ok']]; bp=[r for r in v if r['bp_ok']]
    print(f"d={k[0]} n={k[1]:4d}: SP-dec+restarts {len(sp)}/{len(v)} (plant {sum(r['sp_plant'] for r in v)}) med t solved {st.median([r['sp_t'] for r in sp]) if sp else float('nan'):.1f}s restarts med {st.median([r['sp_restarts'] for r in v])} | "
          f"BP-DFS {len(bp)}/{len(v)} med t solved {st.median([r['bp_t'] for r in bp]) if bp else float('nan'):.1f}s nodes med {st.median([r['bp_nodes'] for r in v])} | survey umax {min(r['sp_umax'] for r in v):.3f}-{max(r['sp_umax'] for r in v):.3f} meanW1 {st.mean(r['sp_meanW1'] for r in v):.4f}")
