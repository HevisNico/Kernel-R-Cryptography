"""Exact F_p polynomial calculus for EC in the packing (Stanley-Reisner) ring.
Monomials = packings (sets of pairwise disjoint edges); x_e * S = S+{e} if disjoint, S if e in S, else 0.
Axioms: for each point v, sum_{e ni v} x_e - 1. Degree-D PC closure: lines of degree <= D, multiply
lines of degree <= D-1 by variables. Returns least D with 1 in C_D.
Independent reference implementation in pure Python, used by xcheck.py against the C++ engine."""

def sr_pc_degree(E, pts, p, Dmax):
    E = [frozenset(e) for e in E]; nE = len(E)
    conf = [[bool(E[i] & E[j]) and i != j for j in range(nE)] for i in range(nE)]
    for D in range(1, Dmax + 1):
        basis = {}  # leading monomial -> row (dict mono->coeff), mono = sorted tuple of edge ids
        key = lambda mo: (len(mo), mo)
        queue = []
        def reduce_insert(row):
            while row:
                lead = max(row, key=key)
                if lead in basis:
                    b = basis[lead]; f = row[lead] * pow(b[lead], p - 2, p) % p
                    for mo, cf in b.items():
                        v = (row.get(mo, 0) - f * cf) % p
                        if v: row[mo] = v
                        else: row.pop(mo, None)
                else:
                    basis[lead] = row
                    if len(lead) <= D - 1: queue.append(row)
                    return lead
            return None
        for v in pts:
            row = {(): p - 1}
            for j, e in enumerate(E):
                if v in e: row[(j,)] = 1
            reduce_insert(row)
            if () in basis: return D
        while queue:
            r = queue.pop()
            for j in range(nE):
                new = {}
                for mo, cf in r.items():
                    if j in mo: nm = mo
                    elif any(conf[j][k] for k in mo): continue
                    else: nm = tuple(sorted(mo + (j,)))
                    v = (new.get(nm, 0) + cf) % p
                    if v: new[nm] = v
                    else: new.pop(nm, None)
                if new and max(len(m) for m in new) <= D:
                    reduce_insert(new)
                    if () in basis: return D
        if () in basis: return D
    return None
