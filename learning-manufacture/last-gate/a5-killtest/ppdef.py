# [V] pp-definability over A5 of: left/right multiplication by constants, conjugation, centre={1},
# constants, inversion, multiplication graph -- from the relations R_b = {(x,y,z): xyz=b} only.
import sys; sys.path.insert(0, '.')
from groups import Group, A5
G = Group(A5()); n = G.n; M = G.mul; e = G.one
def R(b): return {(x, y, M[M[x][y]].__class__ and M[G.inv[M[x][y]]][b] if False else None) for x in range(0)}  # unused
def z_of(x, y, b):  # unique z with x*y*z = b
    return M[G.inv[M[x][y]]][b]
# L_g(x,x') = exists y,z: R_1(x,y,z) & R_g(x',y,z)
def Lrel(g):
    out = set()
    for x in range(n):
        for y in range(n):
            z = z_of(x, y, e)
            for xp in range(n):
                if M[M[xp][y]][z] == g: out.add((x, xp))
    return out
def Rtrel(g):  # exists x,y: R_1(x,y,z) & R_g(x,y,z')
    out = set()
    for x in range(n):
        for y in range(n):
            out.add((z_of(x, y, e), z_of(x, y, g)))
    return out
ok = True
for g in range(n):
    if Lrel(g) != {(x, M[g][x]) for x in range(n)}: ok = False; print('L fail', g)
    if Rtrel(g) != {(z, M[z][g]) for z in range(n)}: ok = False; print('Rt fail', g)
print('left/right multiplication by constants pp-definable:', ok)
# conjugation C_g(u,u') = exists v: L_g(u,v) & Rt_{g^-1}(v,u')
def conj_fixed(g):
    Lg = Lrel(g); Rg = Rtrel(G.inv[g])
    return {u for u in range(n) for (a, v) in Lg if a == u for (b, w) in Rg if b == v and w == u}
# two generators of A5: (0 1 2 3 4) and (0 1 2)
gens = [G.idx[(1, 2, 3, 4, 0)], G.idx[(1, 2, 0, 3, 4)]]
centre = set(range(n))
for g in gens: centre &= conj_fixed(g)
print('pp-defined centre {u : u commutes with the 2 generators} =', centre, ' identity index =', e)
# inversion: Inv(u,v) = exists e': R_1(u,v,e') & e'=1  ; multiplication graph Mul(x,y,u)= exists v: R_1(x,y,v) & Inv(v,u)
Inv = {(u, v) for u in range(n) for v in range(n) if z_of(u, v, e) in centre}
Mul = {(x, y, u) for x in range(n) for y in range(n) for (vv, u) in Inv if vv == z_of(x, y, e)}
print('inversion correct:', Inv == {(u, G.inv[u]) for u in range(n)})
print('multiplication graph correct:', Mul == {(x, y, M[x][y]) for x in range(n) for y in range(n)})
# latin + pairwise uniformity of uniform distribution on R_b
from collections import Counter
b = 7
Rb = [(x, y, z_of(x, y, b)) for x in range(n) for y in range(n)]
pairs = [Counter((t[i], t[j]) for t in Rb) for (i, j) in [(0, 1), (0, 2), (1, 2)]]
print('R_b pairwise uniform:', all(len(c) == n * n and set(c.values()) == {1} for c in pairs))
print('abelian quotient check: commutator subgroup size =', len({M[M[a][c]][M[G.inv[a]][G.inv[c]]] for a in range(n) for c in range(n)}), '(60 => perfect: every element is a product of commutators; here: set of single commutators)')
