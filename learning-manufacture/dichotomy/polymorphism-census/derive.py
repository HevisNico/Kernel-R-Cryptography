"""Derive Gamma_R per rule (residual relations on non-forced writer variables, collected from many small realised
instances over a wide density range) and classify it. Output: derive.json"""
import json, random, sys
from rules import make_rules, instance, constraints, residual_language
from schaefer import schaefer, boolean_siggers, max_gap

def derive(r, reps=400, seed=1):
    rng = random.Random(seed)
    lang = {}; consts = set(); big = {}
    for i in range(reps):
        n = rng.choice([10, 14, 18, 24, 30, 40])
        D = rng.choice([1.5, 2, 3, 4, 6, 8, 10, 12, 14])     # mean port degree
        c = D / r['k']
        maxm = 1
        for x in range(r['k']): maxm = maxm * (n - x) // (x + 1)
        if c * n > 0.8 * maxm: continue
        L, g, S = instance(r, n, c, rng)
        inc, A, fixed = constraints(r, n, L, g)
        out, cs = residual_language(r, n, L, g, inc, A, fixed)
        consts |= cs
        for key, v in out.items():
            if key[0] == 'big': big[key[1]] = big.get(key[1], 0) + v
            else: lang[key] = lang.get(key, 0) + v
    return lang, consts, big

def classify(r, lang, consts, big):
    L = list(lang.keys())
    sch = schaefer(L, consts)
    sig = boolean_siggers(L, consts) if (0 in consts and 1 in consts) else None
    gap = max([max_gap(A, d) for A, d in L] + [0])
    bigshapes = sorted(big)
    if r['k'] == 2:
        # edge CSP; symmetric relations -> general factor (Cornuejols 1988)
        gapbig = any(s.startswith('mod3') for s in bigshapes)
        pred = 'P' if (gap <= 1 and not gapbig) else 'NP-hard'
        why = f'k=2 edge-CSP, general factor, max gap {gap}' + (' (mod3 gaps in big ports)' if gapbig else '')
    else:
        pred = 'P' if (sch or not L) else 'NP-hard'
        why = ('Schaefer: ' + ','.join(sch)) if sch else ('trivial (no residual relation)' if not L else 'Schaefer: none')
    return dict(schaefer=sch, siggers_bool=sig, max_gap=gap, pred=pred, why=why, bigshapes=bigshapes)

def fmt_lang(lang, top=6):
    items = sorted(lang.items(), key=lambda kv: -kv[1])[:top]
    return '; '.join(f"{sorted(A)}/{d}" for (A, d), v in items)

if __name__ == '__main__':
    R = make_rules(); res = []
    for r in R:
        lang, consts, big = derive(r)
        cl = classify(r, lang, consts, big)
        row = dict(rule=r, nrel=len(lang), consts=sorted(consts), lang_top=fmt_lang(lang), **cl)
        res.append(row)
        print(r['name'], '|', row['lang_top'][:90], '| consts', row['consts'], '|', cl['why'], '|', cl['pred'], '| sig', cl['siggers_bool'], flush=True)
    json.dump(res, open('derive.json', 'w'), default=list, indent=0)
