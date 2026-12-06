import numpy as np
from fit import table
def md(path, keys, size, mins, label):
    T = table(path, keys, size, mins); sizes = sorted({s for _, pts, _, _ in T for s, *_ in pts})
    print(f"| {label} | " + " | ".join(f"{size}={s}" for s in sizes) + " | exp fit (×/+30, R²) | power fit (exp., R²) |")
    print("|---" * (len(sizes)+3) + "|")
    for key, pts, f, m in T:
        d = {s: (med, u, nn) for s, med, u, nn, _, _ in pts}
        cells = []
        for s in sizes:
            if s not in d: cells.append("—"); continue
            med, u, nn = d[s]; cells.append(f"{'≥' if 2*u >= nn else ''}{med:,.0f}" + (f" ({u}/{nn} uns)" if u else ""))
        fe = f"×{np.exp(30*f['exp'][0]):.1f}, {f['exp'][1]:.3f}" if f else "—"; fp = f"n^{f['pow'][0]:.1f}, {f['pow'][1]:.3f}" if f else "—"
        print(f"| {', '.join(f'{k}={v}' for k, v in zip(keys, key))} | " + " | ".join(cells) + f" | {fe} | {fp} |")
md('exp1.jsonl', ['t', 'c'], 'n', 60, 'series')
print()
md('exp2.jsonl', ['q'], 'n', 60, 'series')
