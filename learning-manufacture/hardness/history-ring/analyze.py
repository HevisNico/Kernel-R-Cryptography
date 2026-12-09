"""Tables from results/*.jsonl: D over F2/F3, nu, K* (exact or MCMC), D/K*, Hilbert profile of C_{D-1}."""
import json, sys, glob, math
def hilb(d, p):
    piv = d.get('piv%d' % p); prof = d.get('profile') or d.get('prefix')
    if not piv or not prof or len(prof) < len(piv): return None
    N = [sum(prof[:k + 1]) for k in range(len(piv))]; P = [sum(piv[:k + 1]) for k in range(len(piv))]
    return [N[k] - P[k] for k in range(len(piv))], N
for f in sys.argv[1:]:
    rows = [json.loads(l) for l in open(f)]
    print('##', f, len(rows), 'instances')
    for d in rows:
        K = d.get('Kstar') or (round(d['mcmc_mean']) if d.get('mcmc_mean') else None)
        s = '%-55s nu=%s K*=%s D2=%s D3=%s' % (d['info'][:55], d.get('nu'), K, d.get('D2'), d.get('D3'))
        h = hilb(d, 2)
        if h:
            H, N = h; k = len(H) - 1
            s += ' H=%s rho(top,1)=%.3f amb=%.3f' % ([int(x) for x in H], (H[k] - H[k - 1]) / H[k] if H[k] else float('nan'), 1 - N[k - 1] / N[k])
        print(s)
