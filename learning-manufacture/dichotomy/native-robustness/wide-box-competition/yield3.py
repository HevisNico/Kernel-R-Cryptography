"""Task 3: the per-device M2 statement (Lean OwnMargin: every bounded own grid score is >= thr or <= (1-1/8000) thr,
with own cap counts ownK = ceil((ln C - z0)/d)).  Monte Carlo over the uniform box (all 41 constants independent):
  own   : fraction of devices satisfying OwnMargin (the device realises ITS OWN discrete system, Lean device_realises_own_system)
  flip  : fraction whose own system has a reachable silent->fire flip (native competition possible on that device)
  same  : fraction whose own outcome table (on all bounded states) equals the design's centre table (device-independent function)
Also: the convexity argument — if all devices of a convex box satisfy OwnMargin then every bounded (k,S) outcome is
box-constant (IVT along segments), so 'devices differ in which lessons fire' only happens with yield < 100%."""
import sys, math, itertools, numpy as np
from pcell import nominal, perturb, keys
from ana import Gstar, dose
from t1_ana import sample
MU = 1/8000
def device_table(P, n):
    G_ = Gstar(P); thr_lo = (1 - MU)*G_
    K = [max(0, math.ceil((math.log(P['C'][i]) - math.log(P['g0'][i]))/dose(P, i) - 1e-12)) for i in range(n)]
    lvl = lambda i, k: min(P['g0'][i]*math.exp(k*dose(P, i)), P['C'][i])
    subsets = [S for m in range(1, n+1) for S in itertools.combinations(range(n), m)]
    own = True; tab = {}
    for k in itertools.product(*[range(Ki+1) for Ki in K]):
        for S in subsets:
            G = sum(lvl(i, k[i]) for i in S)
            if thr_lo < G < G_: own = False
            tab[(k, S)] = G >= G_
    # reachable flips (all lesson words)
    k0 = tuple([0]*n); seen = {k0}; st = [k0]; flip = False
    while st:
        k = st.pop()
        for S in subsets:
            if not tab[(k, S)]:
                k2 = tuple(min(k[i]+1, K[i]) if i in S else k[i] for i in range(n))
                if any(tab[(k, T)] != tab[(k2, T)] for T in subsets): flip = True
                if k2 not in seen: seen.add(k2); st.append(k2)
    # table restricted to levels (state labels can differ with K); compare by the sorted list of outcomes on reachable states
    return own, flip, tab, K
DES = {
  'nominal (g0 .3/1.2/.3, C 4, 3 ports)': (lambda: nominal(), 3),
  'design A cell (g0 1.287, C 2.084)':   (lambda: _A(), 1),
}
def _A():
    P = nominal(); P['g0'] = [1.287]*3; P['C'] = [2.084]*3; return P
if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
    for name, (mk, n) in DES.items():
        P0 = mk(); _, _, tab0, K0 = device_table(P0, n)
        for e in (0.003, 0.01, 0.03, 0.0814, 0.1, 0.15, 0.2):
            pts = sample(e, N, 99); o = f = s = 0
            for p in pts:
                P = perturb(P0, p); own, flip, tab, K = device_table(P, n)
                o += own; f += (own and flip); s += (own and K == K0 and tab == tab0)
            print(f"{name:40s} eps={e*100:5.1f}%: OwnMargin {o/N*100:6.2f}%   own system has a flip {f/N*100:6.2f}%   own table == centre table {s/N*100:6.2f}%", flush=True)
