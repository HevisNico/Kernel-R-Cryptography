"""Exact rank of the local degree <= 2 evaluation matrix over F_4.
Elements encoded as 0,1,w,w+1; w*w=w+1. Requires NumPy.
"""
from itertools import product, combinations_with_replacement
import numpy as np

MUL = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]], dtype=np.uint8)
INV = np.array([0,1,3,2],dtype=np.uint8)

def rank(mat):
    mat = mat.copy()
    r = 0
    for j in range(mat.shape[1]):
        rows = np.flatnonzero(mat[r:,j])
        if not len(rows):
            continue
        i = r + rows[0]
        mat[[r,i]] = mat[[i,r]]
        mat[r] = MUL[INV[mat[r,j]],mat[r]]
        mat[r+1:] ^= MUL[mat[r+1:,j,None],mat[r,None,:]]
        r += 1
    return r

def mul(a,b):
    return np.stack([MUL[a[:,0],b[:,0]] ^ MUL[a[:,1],b[:,2]],
                     MUL[a[:,0],b[:,1]] ^ MUL[a[:,1],b[:,3]],
                     MUL[a[:,2],b[:,0]] ^ MUL[a[:,3],b[:,2]],
                     MUL[a[:,2],b[:,1]] ^ MUL[a[:,3],b[:,3]]], axis=1)

G = np.array([p for p in product(range(4),repeat=4)
              if MUL[p[0],p[3]] ^ MUL[p[1],p[2]] == 1],dtype=np.uint8)
assert len(G) == 60
A = np.repeat(G,60,axis=0)
B = np.tile(G,(60,1))
C = mul(A,B)[:,[3,1,2,0]] # adj(AB) = inverse(AB)
I = np.array([1,0,0,1],dtype=np.uint8)
assert np.all(mul(mul(A,B),C) == I)
X = np.concatenate([A,B,C],axis=1)
cols = [np.ones(len(X),dtype=np.uint8)] + [X[:,i] for i in range(12)]
cols += [MUL[X[:,i],X[:,j]] for i,j in combinations_with_replacement(range(12),2)]
E = np.stack(cols,axis=1)
r = rank(E)
assert E.shape == (3600,91) and r == 76
print(f'SL2(F4): {len(G)} elements; evaluation matrix {E.shape}; rank {r}; nullity {91-r}')
