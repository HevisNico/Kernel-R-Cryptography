"""Parametrized copy of read-at-entry/cell.py (same event logic; every CELL.md constant is a parameter).
Per-port: C, Lm, Ls, Le, M, m_mark, m_silent, m_error, m_ready, z0. Global: a, kappa, r, rm,
q_fire, q_fast, q_reopen, kz (8), kb (1/2), bmax, b0."""
import math, numpy as np
from scipy.integrate import solve_ivp

def hfun(u, a, k): return a / (a - k) * (math.exp(-k * u) - math.exp(-a * u))

def nominal():
    a = math.log(4); k = 0.5; rm = 1/40
    P = dict(a=a, kappa=k, r=0.1, rm=rm, q_fire=1.0, q_fast=0.25, q_reopen=0.1, kz=8.0, kb=0.5,
             bmax=1.1, b0=2/25)
    P['C'] = [4.0]*3; P['Lm'] = [math.log(5/4)/(1/50)]*3; P['Ls'] = [math.log(8)/(53/50)]*3
    P['Le'] = [math.log(4)/(3/20)]*3; P['M'] = [(1-rm)/hfun(1/50, a, k)]*3
    P['m_mark'] = [1.0]*3; P['m_silent'] = [0.8]*3; P['m_error'] = [0.1]*3; P['m_ready'] = [1/40]*3
    P['g0'] = [0.3, 1.2, 0.3]
    return P

SCAL = ['a','kappa','r','rm','q_fire','q_fast','q_reopen','kz','kb','bmax','b0']
VEC = ['C','Lm','Ls','Le','M','m_mark','m_silent','m_error','m_ready','g0']
def keys():  # list of (name, idx) for every independent constant
    return [(s, None) for s in SCAL] + [(v, i) for v in VEC for i in range(3)]
def perturb(P0, eps):
    """eps: dict (name,idx)->relative factor (e.g. +0.003)."""
    P = {k: (list(v) if isinstance(v, list) else v) for k, v in P0.items()}
    for (n, i), e in eps.items():
        if i is None: P[n] = P0[n] * (1 + e)
        else: P[n][i] = P0[n][i] * (1 + e)
    return P

READY, FAST, SLOW = 0, 1, 2
AR, AM, AS, AE = 0, 1, 2, 3
RT, AT = 1e-10, 1e-12

class Cell:
    def __init__(self, P, z, b=None, q=None, m=None, E=100.0):
        self.Pp = P
        b = P['b0'] if b is None else b; q = P['r'] if q is None else q
        m = [P['rm']]*3 if m is None else m
        self.zc = [math.log(c) for c in P['C']]
        self.y = np.array([q, *m, *z, b, E, 0, 0, 0], float)
        self.P = READY; self.H = [AR, AR, AR]
        self.zcap = [z[i] >= self.zc[i] - 1e-15 for i in range(3)]; self.bcap = b >= P['bmax'] - 1e-15
        self.t = 0.0; self.pulse = [None]*3; self.log = []; self.fires = []; self.minE = E
        self.sec_start = [None]*3; self.sections = []

    def p(self, i, t):
        s = self.pulse[i]
        if s is None: return 0.0
        u = t - s; a = self.Pp['a']
        return a * math.exp(-a * u) if 0 <= u < 1 else 0.0

    def rhs(self, t, y):
        P = self.Pp; a = P['a']; K = P['kappa']
        q = y[0]; m = y[1:4]; z = y[4:7]; b = y[7]; E = y[8]
        d = np.zeros(12); ps = [self.p(i, t) for i in range(3)]; W = 0.0
        if self.P == READY:
            adm = sum(math.exp(z[i]) * ps[i] for i in range(3)); d[0] = K * (P['r'] - q) + adm; W += adm
        elif self.P == FAST: d[0] = -a * q; W += a * q
        else: d[0] = -b * q; W += 1.1
        gate = E > 0; vm = [0.0]*3; ve = [0.0]*3
        for i in range(3):
            Hi = self.H[i]
            if Hi == AR: d[1+i] = K * (P['rm'] - m[i]) + P['M'][i] * ps[i]; W += P['M'][i] * ps[i]
            elif Hi == AM: vm[i] = P['Lm'][i] * m[i]; d[1+i] = -vm[i]; W += vm[i]
            elif Hi == AS: d[1+i] = -P['Ls'][i] * m[i]; W += P['Ls'][i] * m[i]
            else: ve[i] = P['Le'][i] * m[i]; d[1+i] = -ve[i]; W += ve[i]
        for i in range(3):
            if gate and self.P == READY and not self.zcap[i]: d[4+i] = P['kz'] * ve[i]; W += d[4+i]
        if gate and self.P != READY and not self.bcap:
            for i in range(3): d[9+i] = P['kb'] * vm[i]
            d[7] = d[9] + d[10] + d[11]; W += d[7]
        d[8] = 10 * (100 - E) - W
        return d

    def events(self):
        P = self.Pp; ev = []; tags = []
        def mk(fn, direction, tag):
            fn.terminal = True; fn.direction = direction; ev.append(fn); tags.append(tag)
        if self.P == READY: mk(lambda t, y: y[0] - P['q_fire'], 1, ("fire",))
        elif self.P == FAST: mk(lambda t, y: y[0] - P['q_fast'], -1, ("slow",))
        else: mk(lambda t, y: y[0] - P['q_reopen'], -1, ("reopen",))
        for i in range(3):
            Hi = self.H[i]
            if Hi == AR: mk(lambda t, y, i=i: y[1+i] - P['m_mark'][i], 1, ("mark", i))
            elif Hi == AM: mk(lambda t, y, i=i: y[1+i] - P['m_silent'][i], -1, ("silent", i))
            elif Hi == AS: mk(lambda t, y, i=i: y[1+i] - P['m_error'][i], -1, ("error", i))
            else: mk(lambda t, y, i=i: y[1+i] - P['m_ready'][i], -1, ("aready", i))
            if not self.zcap[i]: mk(lambda t, y, i=i: y[4+i] - self.zc[i], 1, ("zcap", i))
        if not self.bcap: mk(lambda t, y: y[7] - P['bmax'], 1, ("bcap",))
        return ev, tags

    def apply(self, tag, t):
        P = self.Pp; k = tag[0]
        if k == "fire": self.P = FAST; self.fires.append(t); self.log.append((t, "FIRE", None))
        elif k == "slow": self.P = SLOW; self.log.append((t, "SLOW", None))
        elif k == "reopen": self.P = READY; self.y[0] = P['q_reopen']; self.log.append((t, "REOPEN", None))
        elif k == "zcap": self.zcap[tag[1]] = True; self.y[4+tag[1]] = self.zc[tag[1]]; self.log.append((t, "ZCAP", tag[1]))
        elif k == "bcap": self.bcap = True; self.y[7] = P['bmax']; self.log.append((t, "BCAP", None))
        else:
            i = tag[1]; nxt = {"mark": AM, "silent": AS, "error": AE, "aready": AR}[k]
            self.close_section(i, t); self.H[i] = nxt
            if nxt in (AM, AE): self.sec_start[i] = (t, self.y.copy())
            self.log.append((t, ["READY","MARK","SILENT","ERROR"][nxt], i))

    def close_section(self, i, t):
        if self.H[i] in (AM, AE) and self.sec_start[i] is not None:
            t0, y0 = self.sec_start[i]; kind = "MARK" if self.H[i] == AM else "ERROR"
            self.sections.append(dict(port=i, kind=kind, t0=t0, t1=t, dz=self.y[4+i]-y0[4+i], db=self.y[9+i]-y0[9+i]))
            self.sec_start[i] = None

    def run_to(self, T):
        guard = 0
        while self.t < T - 1e-14:
            guard += 1
            if guard > 10000: raise RuntimeError("event budget exhausted")
            bps = [s + 1 for s in self.pulse if s is not None and s + 1 > self.t + 1e-15]
            tend = min([T] + bps); ev, tags = self.events()
            sol = solve_ivp(self.rhs, (self.t, tend), self.y, method="DOP853", rtol=RT, atol=AT,
                            events=ev, max_step=0.25)
            if not sol.success: raise RuntimeError(sol.message)
            self.minE = min(self.minE, sol.y[8].min())
            hit = [(te[0], j) for j, te in enumerate(sol.t_events) if len(te)]
            if hit:
                te = min(x[0] for x in hit)
                self.t = te; self.y = sol.y_events[[j for tt, j in hit if tt == te][0]][0].copy()
                for tt, j in sorted(hit):
                    if abs(tt - te) < 1e-12: self.apply(tags[j], te)
                self.settle(te)
            else:
                self.t = tend; self.y = sol.y[:, -1].copy()
                for i in range(3):
                    if self.pulse[i] is not None and self.pulse[i] + 1 <= self.t + 1e-12: self.pulse[i] = None
        return self

    def settle(self, t, tol=1e-9):
        P = self.Pp; changed = True
        while changed:
            changed = False; y = self.y
            if self.P == READY and y[0] >= P['q_fire'] - tol: self.apply(("fire",), t); changed = True
            elif self.P == FAST and y[0] <= P['q_fast'] + tol: self.apply(("slow",), t); changed = True
            elif self.P == SLOW and y[0] <= P['q_reopen'] + tol: self.apply(("reopen",), t); changed = True
            for i in range(3):
                Hi = self.H[i]; m = y[1+i]
                if (Hi == AR and m >= P['m_mark'][i] - tol) or (Hi == AM and m <= P['m_silent'][i] + tol) or \
                   (Hi == AS and m <= P['m_error'][i] + tol) or (Hi == AE and m <= P['m_ready'][i] + tol):
                    self.apply((["mark","silent","error","aready"][Hi], i), t); changed = True
                if not self.zcap[i] and y[4+i] >= self.zc[i] - tol: self.apply(("zcap", i), t)
            if not self.bcap and y[7] >= P['bmax'] - tol: self.apply(("bcap",), t)

    def deliver(self, i, t):
        self.run_to(t)
        if self.pulse[i] is not None:
            self.run_to(self.pulse[i] + 1); self.pulse[i] = None; t = self.t
        self.pulse[i] = t; self.log.append((t, "PULSE", i))

    def quiesce(self, extra=0.0, tmax=3000.0):
        while not (self.P == READY and all(x == AR for x in self.H) and all(s is None for s in self.pulse)):
            if self.t > tmax: return False
            self.run_to(self.t + 0.5)
        self.run_to(self.t + extra); return True
    @property
    def z(self): return self.y[4:7].copy()
    @property
    def b(self): return self.y[7]
