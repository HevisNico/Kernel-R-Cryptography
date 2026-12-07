"""Composition race: final design (aux and t0 from comp_opt at 8.13%) and eps* bisection of the exact certificate."""
import json, math
from comp import design, certify
AUX = dict(M=45.15, Lm=19.93, Ls=1.738, Le=38.39); T0 = 0.7804
def D_at(e): return design(e, t0=T0, aux0=AUX, aux1=AUX)
if __name__ == "__main__":
    lo, hi = 0.07, 0.0815
    for _ in range(30):
        mid = (lo+hi)/2
        if certify(mid, D_at(mid))['ok']: lo = mid
        else: hi = mid
    print(f"composition race: certified eps* = {lo:.6f} (fixed aux, t0={T0})")
    for e in (0.03, 0.06, 0.075, lo):
        D = D_at(e); c = certify(e, D)
        print(f"  eps={e:.5f} ok={c['ok']} g0=w={D['g0']:.5f} C0={D['C0']:.5f} C1={D['C1']:.5f} F latency [{D['F_lat'][0]:.4f},{D['F_lat'][1]:.4f}] "
              f"min margin {c['min_margin']:.3e} min slack {c['min_slack']:+.4f} coinc margin {c['coinc_margin']:.4f} energy {c['energy']:.0f}")
        print("     binding slacks:", sorted(((round(float(v), 4), k) for k, v in c.items() if '.' in k))[:4])
    json.dump(dict(eps=lo, aux=AUX, t0=T0), open('comp_final.json', 'w'))
