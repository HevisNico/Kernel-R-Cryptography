"""Law-only ceilings for competition mechanisms (all 41 constants perturbed by +-eps, per-device margin MU=1/8000).
 Theorem A (previous study): any reachable single-lesson silent->fire flip:   e^{dmin}(1-e)/(1+e) >= R*(1+MU)^2.
 Lemma C (in-cell race with in-cell readout): ports 0,1 at a, port 2 at c;
   birth: {0,2},{1,2} silent  (a+c)(1+e) <= G*min/(1+MU)
   race:  {1,2} fires after {0,2} wrote ports 0,2:  a(1-e) + c(1-e)E >= G*max(1+MU)     (E = e^{dmin})
   readout {0} fires iff port 0 written:              a(1-e)E >= G*max(1+MU)
   => max_x min((1-x)+xE, (1-x)E) = E^2/(2E-1) >= R*(1+MU)^2 (1+e)/(1-e).
 Race without in-cell readout: sup_x ((1-x)+xE) = E  (x=c/(a+c) -> 1): the supremum is Theorem A, not attained.
 Knock (b) mechanisms: a whole MARK under protection adds (m_mark - m_silent)/2 > 0 only while
   m_mark(1-e) > m_silent(1+e), i.e. e < 1/9."""
import math
from scipy.optimize import brentq
from law import gstar_range, d_range, MU
def ratio_need(e):
    lo, hi = gstar_range(e); return hi/lo*(1+MU)**2*(1+e)/(1-e)
def thmA(e): return math.exp(d_range(e)[0]) - ratio_need(e)
def lemC(e):
    E = math.exp(d_range(e)[0]); return E*E/(2*E-1) - ratio_need(e)
def lemC_x(e):
    E = math.exp(d_range(e)[0]); return (E-1)/(2*E-1)
def race_noreadout(e, x):
    E = math.exp(d_range(e)[0]); return (1-x)+x*E - ratio_need(e)
if __name__ == "__main__":
    eA = brentq(thmA, 1e-4, 0.3, xtol=1e-12); eC = brentq(lemC, 1e-4, 0.3, xtol=1e-12)
    print(f"Theorem A ceiling (any reachable flip)                : eps <= {eA:.6f}")
    print(f"Lemma C ceiling (in-cell race + in-cell readout {{0}}) : eps <= {eC:.6f}   optimal c/(a+c) = {lemC_x(eC):.4f}")
    for x in (0.5, 0.8, 0.9, 0.95, 0.99):
        print(f"race without in-cell readout, c/(a+c) = {x:.2f}           : eps <= {brentq(lambda e: race_noreadout(e, x), 1e-4, 0.3, xtol=1e-12):.6f}")
    print(f"knock (b) dose exists only for eps < 1/9 = {1/9:.6f}")
    for e in (0.01, 0.03, eC, 0.05, eA):
        print(f"  eps={e:.4f}: E=e^dmin={math.exp(d_range(e)[0]):.4f}  E^2/(2E-1)={math.exp(d_range(e)[0])**2/(2*math.exp(d_range(e)[0])-1):.4f}  needed {ratio_need(e):.4f}")
