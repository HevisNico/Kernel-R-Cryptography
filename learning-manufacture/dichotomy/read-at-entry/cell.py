"""Event-driven native simulator of one kernel-R cell (model/CELL.md, nominal constants).
Piecewise ODE integration (scipy DOP853, tight tolerances) between pulse breakpoints, with
event detection for every mode threshold (first crossings within the current mode) and
cap contacts (monotone projection). Energy integrated; gates checked open (E>0).
State vector y = [q, m0, m1, m2, z0, z1, z2, b, E, Ib0, Ib1, Ib2]  (Ib_i = b written by port i MARK)."""
import math
import numpy as np
from scipy.integrate import solve_ivp

A = math.log(4); KAPPA = 0.5; R = 0.1; RM = 1 / 40
Q_FIRE, Q_FAST, Q_REOPEN = 1.0, 0.25, 0.1
M_MARK, M_SILENT, M_ERROR, M_READY = 1.0, 0.8, 0.1, 1 / 40
L_M = math.log(5 / 4) / (1 / 50); L_S = math.log(8) / (53 / 50); L_E = math.log(4) / (3 / 20)
def h(u): return A / (A - KAPPA) * (math.exp(-KAPPA * u) - math.exp(-A * u))
M_GAIN = (1 - RM) / h(1 / 50)
Z_CAP = math.log(4); B_CAP = 1.1; B0 = 2 / 25
READY, FAST, SLOW = 0, 1, 2
AR, AM, AS, AE = 0, 1, 2, 3
MODEN = {0: "READY", 1: "FAST", 2: "SLOW"}; AUXN = {0: "READY", 1: "MARK", 2: "SILENT", 3: "ERROR"}
RT, AT = 1e-10, 1e-12


class Cell:
    def __init__(self, z, b=B0, q=R, m=(RM, RM, RM), E=100.0):
        self.y = np.array([q, *m, *z, b, E, 0, 0, 0], float)
        self.P = READY; self.H = [AR, AR, AR]
        self.zcap = [z[i] >= Z_CAP - 1e-15 for i in range(3)]; self.bcap = b >= B_CAP - 1e-15
        self.t = 0.0
        self.pulse = [None, None, None]   # arrival time of active raw pulse per port
        self.log = []                     # (t, kind, detail)
        self.fires = []
        self.minE = E
        # per-section accounting
        self.sec_start = [None] * 3       # (t, mode-at-start snapshot) of current MARK/ERROR section
        self.sections = []                # dicts: port, kind, t0, t1, dz or db, prot fraction

    # ---------- field ----------
    def p(self, i, t):
        s = self.pulse[i]
        if s is None: return 0.0
        u = t - s
        return A * math.exp(-A * u) if 0 <= u < 1 else 0.0

    def fire_current(self, t):
        return sum(A * math.exp(-A * (t - F)) for F in self.fires if 0 <= t - F < 1)

    def rhs(self, t, y):
        q = y[0]; m = y[1:4]; z = y[4:7]; b = y[7]; E = y[8]
        d = np.zeros(12)
        ps = [self.p(i, t) for i in range(3)]
        W = 0.0
        if self.P == READY:
            adm = sum(math.exp(z[i]) * ps[i] for i in range(3))
            d[0] = KAPPA * (R - q) + adm; W += adm
        elif self.P == FAST:
            d[0] = -A * q; W += A * q
        else:
            d[0] = -b * q; W += 1.1
        gate = E > 0
        vm = [0.0] * 3; ve = [0.0] * 3
        for i in range(3):
            Hi = self.H[i]
            if Hi == AR:
                d[1 + i] = KAPPA * (RM - m[i]) + M_GAIN * ps[i]; W += M_GAIN * ps[i]
            elif Hi == AM:
                vm[i] = L_M * m[i]; d[1 + i] = -vm[i]; W += vm[i]
            elif Hi == AS:
                d[1 + i] = -L_S * m[i]; W += L_S * m[i]
            else:
                ve[i] = L_E * m[i]; d[1 + i] = -ve[i]; W += ve[i]
        for i in range(3):
            if gate and self.P == READY and not self.zcap[i]:
                d[4 + i] = 8 * ve[i]; W += d[4 + i]
        if gate and self.P != READY and not self.bcap:
            for i in range(3):
                d[9 + i] = 0.5 * vm[i]
            d[7] = d[9] + d[10] + d[11]; W += d[7]
        d[8] = 10 * (100 - E) - W
        return d

    # ---------- events for current discrete mode ----------
    def events(self):
        ev = []; tags = []
        def mk(fn, direction, tag):
            fn.terminal = True; fn.direction = direction; ev.append(fn); tags.append(tag)
        if self.P == READY: mk(lambda t, y: y[0] - Q_FIRE, 1, ("fire",))
        elif self.P == FAST: mk(lambda t, y: y[0] - Q_FAST, -1, ("slow",))
        else: mk(lambda t, y: y[0] - Q_REOPEN, -1, ("reopen",))
        for i in range(3):
            Hi = self.H[i]
            if Hi == AR: mk(lambda t, y, i=i: y[1 + i] - M_MARK, 1, ("mark", i))
            elif Hi == AM: mk(lambda t, y, i=i: y[1 + i] - M_SILENT, -1, ("silent", i))
            elif Hi == AS: mk(lambda t, y, i=i: y[1 + i] - M_ERROR, -1, ("error", i))
            else: mk(lambda t, y, i=i: y[1 + i] - M_READY, -1, ("aready", i))
            if not self.zcap[i]: mk(lambda t, y, i=i: y[4 + i] - Z_CAP, 1, ("zcap", i))
        if not self.bcap: mk(lambda t, y: y[7] - B_CAP, 1, ("bcap",))
        return ev, tags

    def apply(self, tag, t):
        k = tag[0]
        if k == "fire": self.P = FAST; self.fires.append(t); self.log.append((t, "FIRE", None))
        elif k == "slow": self.P = SLOW; self.log.append((t, "SLOW", None))
        elif k == "reopen": self.P = READY; self.y[0] = Q_REOPEN; self.log.append((t, "REOPEN", None))
        elif k == "zcap": self.zcap[tag[1]] = True; self.y[4 + tag[1]] = Z_CAP; self.log.append((t, "ZCAP", tag[1]))
        elif k == "bcap": self.bcap = True; self.y[7] = B_CAP; self.log.append((t, "BCAP", None))
        else:
            i = tag[1]
            nxt = {"mark": AM, "silent": AS, "error": AE, "aready": AR}[k]
            self.close_section(i, t)
            self.H[i] = nxt
            if nxt in (AM, AE): self.sec_start[i] = (t, self.y.copy(), [])
            self.log.append((t, AUXN[nxt], i))

    def close_section(self, i, t):
        if self.H[i] in (AM, AE) and self.sec_start[i] is not None:
            t0, y0, prot = self.sec_start[i]
            kind = "MARK" if self.H[i] == AM else "ERROR"
            rec = dict(port=i, kind=kind, t0=t0, t1=t,
                       dz=(self.y[4 + i] - y0[4 + i]), db=(self.y[9 + i] - y0[9 + i]))
            self.sections.append(rec); self.sec_start[i] = None

    def run_to(self, T):
        """advance to T (no new deliveries inside)."""
        guard = 0
        while self.t < T - 1e-14:
            guard += 1
            if guard > 10000: raise RuntimeError("event budget exhausted")
            # next pulse expiry breakpoint
            bps = [s + 1 for s in self.pulse if s is not None and s + 1 > self.t + 1e-15]
            tend = min([T] + bps)
            ev, tags = self.events()
            sol = solve_ivp(self.rhs, (self.t, tend), self.y, method="DOP853", rtol=RT, atol=AT,
                            events=ev, dense_output=False, max_step=0.25)
            if not sol.success: raise RuntimeError(sol.message)
            self.minE = min(self.minE, sol.y[8].min())
            hit = [(te[0], j) for j, te in enumerate(sol.t_events) if len(te)]
            if hit:
                te = min(x[0] for x in hit)
                self.t = te; self.y = sol.y_events[[j for tt, j in hit if tt == te][0]][0].copy()
                # apply all coincident events (resolve sequentially, re-check)
                for tt, j in sorted(hit):
                    if abs(tt - te) < 1e-12: self.apply(tags[j], te)
                self.settle(te)
            else:
                self.t = tend; self.y = sol.y[:, -1].copy()
                for i in range(3):
                    if self.pulse[i] is not None and self.pulse[i] + 1 <= self.t + 1e-12: self.pulse[i] = None
        return self

    def settle(self, t, tol=1e-9):
        # apply any guard already met (coincident crossings the solver stopped short of)
        changed = True
        while changed:
            changed = False
            y = self.y
            if self.P == READY and y[0] >= Q_FIRE - tol: self.apply(("fire",), t); changed = True
            elif self.P == FAST and y[0] <= Q_FAST + tol: self.apply(("slow",), t); changed = True
            elif self.P == SLOW and y[0] <= Q_REOPEN + tol: self.apply(("reopen",), t); changed = True
            for i in range(3):
                Hi = self.H[i]; m = y[1 + i]
                if (Hi == AR and m >= M_MARK - tol) or (Hi == AM and m <= M_SILENT + tol) or \
                   (Hi == AS and m <= M_ERROR + tol) or (Hi == AE and m <= M_READY + tol):
                    self.apply((["mark", "silent", "error", "aready"][Hi], i), t); changed = True
                if not self.zcap[i] and y[4 + i] >= Z_CAP - tol: self.apply(("zcap", i), t)
            if not self.bcap and y[7] >= B_CAP - tol: self.apply(("bcap",), t)

    def deliver(self, i, t):
        self.run_to(t)
        if self.pulse[i] is not None:  # slot occupied: block until expiry (per CELL.md)
            self.run_to(self.pulse[i] + 1); self.pulse[i] = None
            t = self.t
        self.pulse[i] = t
        self.log.append((t, "PULSE", i))

    def quiesce(self, extra=0.0, tmax=2000.0):
        """run until main READY, all aux READY, no pulse; then extra."""
        while not (self.P == READY and all(x == AR for x in self.H) and all(s is None for s in self.pulse)):
            if self.t > tmax: return False
            self.run_to(self.t + 0.5)
        self.run_to(self.t + extra)
        return True

    @property
    def z(self): return self.y[4:7].copy()
    @property
    def b(self): return self.y[7]
