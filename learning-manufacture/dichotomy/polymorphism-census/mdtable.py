import json, collections
T = json.load(open('table.json'))
def short(lang):
    parts = lang.split('; ')[:4]
    out = []
    for p in parts:
        A, d = p.rsplit('/', 1); A = json.loads(A)
        d = int(d)
        if len(A) == 1: out.append(f"={A[0]}/{d}")
        elif A == list(range(A[0], d + 1)): out.append(f"≥{A[0]}/{d}")
        elif all(b - a == 2 for a, b in zip(A, A[1:])): out.append(f"par{A[0]%2}/{d}")
        else: out.append(f"{{{','.join(map(str,A))}}}/{d}")
    return ' '.join(out)
def ing(t):
    i = t['ing']
    if t['name'].startswith('free'): return 'gate,mono' + (',whole' if i['whole'] else '')
    s = []
    if i['guard']: s.append('G')
    if i.get('satveto'): s.append('sat-veto')
    s.append('mono')
    if i['whole']: s.append('whole')
    return ','.join(s)
print('| # | rule | ingredients | Γ_R (top residual relations; consts) | class (Schaefer / k=2 general factor) | pred | collapse | median conflicts by n (worst of D=9,12) | fit exp vs power | measured | agree? |')
print('|---|---|---|---|---|---|---|---|---|---|---|')
for i, t in enumerate(T):
    f = t['fit']
    fs = f"×{f['exp_per30']:.1f}/30 (R² {f['exp_r2']:.2f}) vs n^{f['pow']:.1f} (R² {f['pow_r2']:.2f})" if f else '–'
    col = 'exact' if t['method'] == 'count' else f"fails ({t['collapse']} realisable)"
    print(f"| {i} | {t['name']} | {ing(t)} | {short(t['lang']) if t['lang'] else '∅'}; {''.join(map(str,t['consts']))} | {t['cls']} | {t['pred']} | {col} | D={t['D']}: {t['ser']} | {fs} | {t['lab']} | {t['agree']} |")
c = collections.Counter((t['pred'], t['lab']) for t in T)
print()
print('| predicted \\ measured | easy (≤1k) | poly | wall-limited (CEGAR, undetermined) | EXP? | EXP (censored or exp-fit) |')
print('|---|---|---|---|---|---|')
for p in ('P', 'NP-hard'):
    print(f"| {p} | " + ' | '.join(str(c.get((p, l), 0)) for l in ('easy', 'poly', 'wall', 'EXP?', 'EXP')) + ' |')
