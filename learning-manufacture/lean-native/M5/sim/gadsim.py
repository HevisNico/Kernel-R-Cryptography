"""Event-exact simulation of the native gadget NativeGold.net P S on persistent cells (b carried
across lessons), with a discrete Net reference.  Cells: pcell.Cell (this folder), one per gadget cell.
Usage: build(n,m,P,S,design,device_mode,seed) -> G; G.run(history) -> report."""
import math, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import pcell
EPS = 0.003
def dec(y, k): return (y >> k) & 1
def leafPar(y): return (30 + y) // 2

class Net:
    """cells: list of kinds in topological order; ports: list of dict(kind,cell,slot,src) ."""
    def __init__(self, n, m, P, S, clock=False):
        self.n, self.m, self.P, self.S = n, m, P, S
        kinds = []
        for i in range(n):
            for v in (0, 1): kinds.append(('r', i, v))
        for j in range(m):
            for y in range(32): kinds.append(('ua', j, y))
        for j in range(m):
            for y in range(32): kinds.append(('ub', j, y))
        for j in range(m):
            for y in range(32): kinds.append(('d', j, y))
        for j in range(m):
            for v in (0, 1):
                for i in range(30, -1, -1): kinds.append(('t', j, v, i))
        for j in range(m): kinds.append(('o', j))
        self.kinds = kinds; self.idx = {k: c for c, k in enumerate(kinds)}
        ports = []
        def add(name, kind, slot, src): ports.append(dict(name=name, cell=self.idx[kind], slot=slot, src=src))
        for i in range(n):
            for v in (0, 1):
                add(('rL', i, v), ('r', i, v), 0, ('line', ('a' if v else 'b', i)))
                add(('rC', i, v), ('r', i, v), 1, ('line', ('c', i)))
                add(('rW', i, v), ('r', i, v), 2, ('line', ('w',)))
        for j in range(m):
            for y in range(32):
                for k in range(3):
                    pos = k + 2
                    add(('uaP', j, y, k), ('ua', j, y), k, ('cell', self.idx[('r', S[j][pos], 1 - dec(y, pos))]))
                for k in range(2):
                    add(('ubP', j, y, k), ('ub', j, y), k, ('cell', self.idx[('r', S[j][k], 1 - dec(y, k))]))
                add(('ubU', j, y), ('ub', j, y), 2, ('cell', self.idx[('ua', j, y)]))
                add(('dP', j, y), ('d', j, y), 0, ('line', ('d',)))
                add(('dQ', j, y), ('d', j, y), 1, ('cell', self.idx[('ub', j, y)]))
                v = P[j](y)
                add(('zM', j, y), ('t', j, v, leafPar(y)), y % 2, ('cell', self.idx[('d', j, y)]))
            for v in (0, 1):
                for i in range(15):
                    for b in (0, 1):
                        add(('tC', j, v, i, b), ('t', j, v, i), b, ('cell', self.idx[('t', j, v, 2 * i + 1 + b)]))
                if clock: add(('tK', j, v), ('t', j, v, 0), 2, ('line', ('w',)))
                add(('oZ', j, v), ('o', j), 0 if v else 1, ('cell', self.idx[('t', j, v, 0)]))
            add(('oE', j), ('o', j), 2, ('line', ('e',)))
        self.ports = ports
        self.by_cell = [[] for _ in kinds]
        for pi, p in enumerate(ports): self.by_cell[p['cell']].append(pi)
        self.theta = [1 if k[0] in ('r', 'd', 'o') else 0 for k in kinds]

def lesson_lines(n, name):
    if name[0] == 'pair':
        i, v = name[1], name[2]
        return {('a' if v else 'b', i), ('c', i), ('e',)}
    if name == 'E':
        return {('a', i) for i in range(n)} | {('b', i) for i in range(n)} | {('d',), ('e',), ('w',)}
    if name == 'R': return {('d',)}
    if name == 'F': return {('w',), ('e',)}

def net_step(N, g, lines):
    """synchronous Net semantics (cap 1). Returns (new g, fires list)."""
    fires = [False] * len(N.kinds); pulsed = [[] for _ in N.kinds]
    for c in range(len(N.kinds)):
        for pi in N.by_cell[c]:
            s = N.ports[pi]['src']
            if (s[0] == 'line' and s[1] in lines) or (s[0] == 'cell' and fires[s[1]]): pulsed[c].append(pi)
        if pulsed[c] and sum(g[pi] for pi in pulsed[c]) >= N.theta[c]: fires[c] = True
    g2 = list(g)
    for c in range(len(N.kinds)):
        if not fires[c]:
            for pi in pulsed[c]: g2[pi] = min(1, g2[pi] + 1)
    return g2, fires, pulsed

# ---------------- physical layer -----------------
def design_gain(kindname, slot, D):
    if kindname == 'r': return [0.43, 1.0, 1.0][slot]
    if kindname in ('d', 'o'): return 1.2
    return D['or_gain']

def sample_params(mode, rng, nports=3):
    """per-cell parameter multipliers in the +-EPS box. mode: nom, rand, slow, fast"""
    def f(sign_slow):
        if mode == 'nom': return 1.0
        if mode == 'rand': return 1 + EPS * rng.uniform(-1, 1)
        s = sign_slow if mode == 'slow' else -sign_slow
        return 1 + EPS * s
    P = pcell.nominal()
    P['m_error'] = [0.08 * f(-1) for _ in range(3)]     # slow: lower ERROR entry -> later ERROR
    P['m_ready'] = [0.005 * f(-1) for _ in range(3)]
    P['q_fire'] = 1.0 * f(+1)
    P['C'] = [4.0 * f(-1) for _ in range(3)]
    P['Lm'] = [x * f(-1) for x in P['Lm']]
    P['Ls'] = [x * f(-1) for x in P['Ls']]
    P['Le'] = [x * f(-1) for x in P['Le']]
    P['M'] = [x * f(-1) for x in P['M']]
    gmul = [f(-1) for _ in range(3)]
    return P, gmul

class Gadget:
    def __init__(self, n, m, Pfun, S, D, mode='nom', seed=0):
        self.N = Net(n, m, Pfun, S, clock=D.get('clock', False)); self.D = D
        rng = random.Random(seed); self.cells = []; self.z0 = []
        for c, k in enumerate(self.N.kinds):
            P, gmul = sample_params(mode if not isinstance(mode, dict) else mode.get(k[0], 'nom'), rng)
            P['b0'] = D['b0']
            z = []
            for s in range(3):
                g = design_gain(k[0], s, D) * gmul[s]
                zz = math.log(g)
                if k[0] in ('ua', 'ub', 't') and D.get('saturate', False): zz = math.log(P['C'][s])
                zz = min(zz, math.log(P['C'][s]))
                z.append(zz)
            cell = pcell.Cell(P, z, b=D['b0'])
            self.cells.append(cell); self.z0.append(list(z))
        self.g = [0] * len(self.N.ports); self.T = 0.0; self.log = []

    def delay(self, p, les):
        return self.D['delay'](p['name'], les)

    def lesson(self, name, span=30.0):
        N = self.N; lines = lesson_lines(N.n, name); T = self.T
        g_net, fires_net, pulsed_net = net_step(N, self.g, lines)
        firetimes = [[] for _ in N.kinds]; bad = []
        for c in range(len(N.kinds)):
            dels = []
            for pi in N.by_cell[c]:
                p = N.ports[pi]; s = p['src']
                if s[0] == 'line' and s[1] in lines: dels.append((T + self.delay(p, name), p['slot'], pi))
                elif s[0] == 'cell':
                    for tf in firetimes[s[1]]: dels.append((tf + self.delay(p, name), p['slot'], pi))
            cell = self.cells[c]
            if not dels:
                self._relax(cell, T + span); continue
            nf0 = len(cell.fires); b0 = cell.b
            for t, sl, pi in sorted(dels): cell.deliver(sl, t)
            ok = cell.quiesce(tmax=T + span - 1e-6)
            if not ok or cell.t > T + span: bad.append(('noquiesce', N.kinds[c]))
            self._relax(cell, T + span)
            firetimes[c] = cell.fires[nf0:]
            arr = sorted(t - T for t, _, _ in dels)
            self.log.append(dict(lesson=str(name), cell=N.kinds[c], arr=arr, fires=[t - T for t in firetimes[c]],
                                 db=cell.b - b0, b=cell.b))
            if len(firetimes[c]) > 1: bad.append(('multifire', N.kinds[c], firetimes[c]))
            if bool(firetimes[c]) != fires_net[c]: bad.append(('firemismatch', N.kinds[c], fires_net[c]))
        # read counts
        g_phys = list(self.g)
        for pi, p in enumerate(N.ports):
            c = p['cell']; s = p['slot']; zc = self.cells[c].y[4 + s]; z0 = self.z0[c][s]
            if abs(zc - z0) < 1e-7: g_phys[pi] = 0
            else:
                g_phys[pi] = 1
                exp1 = min(z0 + 8 * (self.cells[c].Pp['m_error'][s] - self.cells[c].Pp['m_ready'][s]),
                           math.log(self.cells[c].Pp['C'][s]))
                if abs(zc - exp1) > 1e-5: bad.append(('offgrid', p['name'], zc - z0))
        for pi in range(len(N.ports)):
            if g_phys[pi] != g_net[pi]: bad.append(('countmismatch', N.ports[pi]['name'], g_phys[pi], g_net[pi]))
        self.g = g_net; self.T = T + span
        return bad

    def _relax(self, cell, Tend):
        if cell.t < Tend:
            dt = Tend - cell.t; P = cell.Pp
            cell.y[0] = P['r'] + (cell.y[0] - P['r']) * math.exp(-P['kappa'] * dt)
            for i in range(3): cell.y[1 + i] = P['rm'] + (cell.y[1 + i] - P['rm']) * math.exp(-P['kappa'] * dt)
            cell.y[8] = 100 + (cell.y[8] - 100) * math.exp(-10 * dt)
            cell.t = Tend
        cell.pulse = [None] * 3

def honest(n, x):
    h = []
    for i in range(n): h += [('pair', i, x[i]), ('pair', i, x[i])]
    return h + ['E', 'R', 'F']
