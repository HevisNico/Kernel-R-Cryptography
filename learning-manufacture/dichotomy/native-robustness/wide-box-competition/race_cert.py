"""Task 2a: final in-cell race designs and their exact certificates (M2 table with per-device margin, race property,
readout, M1 timing slacks over the reachable fire states), with eps* bisection for each fixed design.
 RACE_R (readable): family {{0,2},{1,2},{0},{1}}; readout = number of silent {0} presentations before FIRE (1 vs 2).
 RACE_F (formal):   family {{0,2},{1,2}}; ports 0,1 nearly weightless (outcome not readable inside the cell)."""
import sys, math
from cellcheck import certify_cell, is_race, readout_counts
from chain import lat, thr_range, ak_corners
from aux import m1_slacks, energy_bound
from law import MU
AUX = dict(M=46.0, Lm=20.0, Ls=1.72, Le=9.4)                    # design A's aux, every port
RACES = {
  'R': dict(g0=[0.7006, 0.7006, 0.6930], C=[3.1726, 3.1726, 2.2684], fam=[(0, 2), (1, 2), (0,), (1,)], readout=True),
  'F': dict(g0=[0.0112, 0.0112, 1.2630], C=[0.03, 0.03, 2.15], fam=[(0, 2), (1, 2)], readout=False),
}
KEYS = ['F_minus_markend', 'errstart_minus_F', 'reopen_minus_errend', 'auxend_minus_pulseend', 'errstart_minus_pulseend']
def certify(name, e, bhi=1.1):
    R = RACES[name]; s = certify_cell(e, R['g0'], R['C'], R['fam'])
    out = dict(ok=False)
    if s is None: out['why'] = 'table not box-constant with margin'; return out, None
    if not is_race(s, (0, 2), (1, 2)): out['why'] = 'no race'; return out, s
    kx = s.step[((0, 0, 0), (0, 2))]; ky = s.step[((0, 0, 0), (1, 2))]
    if R['readout']:
        out['readout'] = (readout_counts(s, kx, (0,)), readout_counts(s, ky, (0,)))
        if out['readout'][0] == out['readout'][1]: out['why'] = 'readout fails'; return out, s
    tl, th = thr_range(e)
    Glo = min(g[0] for g in s.Gfire); Ghi = max(g[1] for g in s.Gfire)
    Fmin = min(lat(Ghi, a, k, tl) for a, k in ak_corners(e)); Ls = [lat(Glo, a, k, th) for a, k in ak_corners(e)]
    Fmax = 1.0 if any(L is None for L in Ls) else max(Ls)
    sl = m1_slacks(e, AUX, Fmin, Fmax, 0.0, bhi)
    out.update({k: sl[k] for k in KEYS}); out['F'] = (Fmin, Fmax); out['states'] = len(s.states)
    out['marg'] = dict(s.marg); out['energy'] = energy_bound(e, max(R['C']), AUX)
    out['ok'] = min(sl[k] for k in KEYS) > 0 and out['energy'] < 500
    return out, s
if __name__ == "__main__":
    for name in RACES:
        lo, hi = 0.0, 0.0814
        for _ in range(40):
            mid = (lo+hi)/2
            if certify(name, mid)[0]['ok']: lo = mid
            else: hi = mid
        print(f"race design {name}: g0={RACES[name]['g0']} C={RACES[name]['C']} aux={AUX}: certified eps* = {lo:.5f}")
        for e in (0.01, 0.03, lo, hi + 1e-4):
            o, s = certify(name, e)
            print(f"   eps={e:.5f}: ok={o['ok']} {o.get('why', '')} states={o.get('states')} margins={ {k: round(v, 6) for k, v in o.get('marg', {}).items()} } readout={o.get('readout')} "
                  f"F={tuple(round(x, 4) for x in o.get('F', ()))} M1 min slack={min([o[k] for k in KEYS if k in o], default=float('nan')):+.4f}")
        if name == 'R':
            o, s = certify(name, lo)
            print("   reachable table (state, lesson) -> fire, next state:")
            for (k, S), v in sorted(s.out.items()): print(f"      {k} {S}: {'FIRE' if v else 'silent -> ' + str(s.step[(k, S)])}")
