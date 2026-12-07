"""The optimised designs (law constants untouched).  Returns pcell parameter dicts.
Design A ('widest', target eps 7.75%): learning cells use ONE port (or only singleton lessons);
Design B ('batch', target eps 7.35%): learning cells with 3 ports, all 7 subsets as batch lessons, skew <= 1e-3.
In both, one dose flips a singleton from silent to fire; every subset of >= 2 ports fires from birth;
AND cells: 2 non-learning ports with weight w = cap (third port unused)."""
import math
from pcell import nominal
DESIGNS = {
  'A': dict(g0=1.287, C=2.084, M=46.0, Lm=20.0, Ls=1.72, Le=9.4, w=1.287, nports=1, skews=[0.0], eps_target=0.0775),
  'B': dict(g0=1.302, C=2.121, M=55.0, Lm=33.0, Ls=1.72, Le=15.6, w=1.302, nports=3, skews=[0.0, 1e-3], eps_target=0.0735),
}
def learning_cell(name):
    D = DESIGNS[name]; P = nominal()
    for i in range(3):
        P['g0'][i] = D['g0']; P['C'][i] = D['C']; P['M'][i] = D['M']; P['Lm'][i] = D['Lm']; P['Ls'][i] = D['Ls']; P['Le'][i] = D['Le']
    return P
def and_cell(name):
    D = DESIGNS[name]; P = nominal()
    for i in range(2): P['g0'][i] = D['w']; P['C'][i] = D['w']
    return P
