import os
import random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lastgate_check import *
random.seed(7)

def rand_hard_f_add(n, p):
    N = 1<<n
    while True:
        wts = [random.random() for _ in range(n)]
        th = random.uniform(0.3, 0.7)*sum(wts)
        g = [sum(wts[i] for i in range(n) if x>>i & 1) >= th for x in range(N)]
        if not g[0] and g[N-1]: break
    phi = [0]*N
    for x in range(N):
        if g[x] and any(not g[x ^ (1<<i)] for i in range(n) if x>>i & 1):
            phi[x] = 1
        elif random.random() < p: phi[x] = 1
    phi[0] = 0; phi[N-1] = 0
    return [((pc(x)+1) % 2) ^ phi[x] for x in range(N)]

import lastgate_check
lastgate_check.rand_hard_f = lambda n: rand_hard_f_add(n, random.choice([0.0, 0.05, 0.2]))
print('hard7', check_hard(7, 150))
print('hard3', check_hard(3, 500))

# Lemma A / Lex formula check on random circuits with NOT gates
def rand_circuit(n, size, r):
    # gates: ('in',i) | ('and',a,b) | ('or',a,b) | ('not',a); exactly r NOTs
    gates = [('in', i) for i in range(n)] + [('c0',), ('c1',)]
    nots_left = r
    for k in range(size):
        if nots_left and random.random() < r/size*2:
            gates.append(('not', random.randrange(len(gates)))); nots_left -= 1
        else:
            gates.append((random.choice(['and','or']), random.randrange(len(gates)), random.randrange(len(gates))))
    while nots_left:
        gates.append(('not', random.randrange(len(gates)))); nots_left -= 1
    return gates

def evaluate(gates, x, n, forced=None):
    # forced: list of values for NOT gates in order (or None)
    val = []; zs = []; ins = []
    for g in gates:
        if g[0]=='in': v = x>>g[1] & 1
        elif g[0]=='c0': v = 0
        elif g[0]=='c1': v = 1
        elif g[0]=='and': v = val[g[1]] & val[g[2]]
        elif g[0]=='or': v = val[g[1]] | val[g[2]]
        else:
            k = len(zs); ins.append(val[g[1]])
            v = (1-val[g[1]]) if forced is None or k >= len(forced) else forced[k]
            zs.append(v)
        val.append(v)
    return val[-1], zs, ins

def lex_le(z, s):
    return tuple(z) <= tuple(s)

bad = 0; tot = 0
for trial in range(300):
    n = random.randint(3,6); r = random.randint(1,4)
    C = rand_circuit(n, random.randint(5,25), r)
    N = 1<<n
    zv = {x: evaluate(C, x, n)[1] for x in range(N)}
    # lex-antitone check
    for x in range(N):
        for i in range(n):
            if not x>>i & 1:
                assert tuple(zv[x|(1<<i)]) <= tuple(zv[x])
    for s in itertools.product([0,1], repeat=r):
        for x in range(N):
            # formula: Phi_i = g_i^{s<i} op Phi_{i+1}
            phi = 1
            for i in reversed(range(r)):
                gi = evaluate(C, x, n, forced=list(s[:i]))[2][i]
                phi = (gi | phi) if s[i]==1 else (gi & phi)
            tot += 1
            if phi != int(lex_le(zv[x], s)): bad += 1
print('lex formula mismatches', bad, 'of', tot)
