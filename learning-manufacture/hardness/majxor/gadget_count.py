"""Cell counts / depths for computing MAJ5∘XOR_r per output with native cells (fan-in<=3, theta<=1).
(A) minterm detector gadget generalised to arity k=5r (NativeGadget's design with Fin (2^k)):
    per output: 2^k * ceil((k-1)/2) U-cells (3-input OR tree of mismatch literals) + 2^k detectors
    + 2(2^k-1) binary OR-tree nodes + 1 readout.  Depth in E: ceil(log3 k); depth in R: k (binary trees).
(B) structured, using the EXISTING Lean gadget NativeGold.net unchanged on an extended CSP:
    n' = n + 5m variables (block parities z_{j,t} as extra race bits), m' = 6m outputs:
    5m checks  z_{j,t} xor XOR_r(block) = 0  (arity r+1 <= 5, padded by repeating a position)
    and m outputs MAJ5(z_{j,1..5}) = y_j.  Cells 2n' + 159 m'.  Depth 2 (E) / 5 (R) as for xorAnd."""
import math
def minterm(k):
    U = (1 << k) * math.ceil((k - 1) / 2); D = 1 << k; T = 2 * ((1 << k) - 1)
    return U + D + T + 1, math.ceil(math.log(k, 3) - 1e-9), k
for r in (1, 2, 3):
    k = 5 * r; c, dE, dR = minterm(k)
    print(f"r={r} k={k}: (A) minterm cells/output={c}, depth E={dE}, depth R={dR};  "
          f"(B) structured cells = 2n + {10 + 6*159 if r > 1 else 159}m, depth E=2, R=5")
print("specialised arity-(r+1) check gadget (not in Lean): check cells =", minterm(4)[0], "(r=3), total 2n +", 10 + 5 * minterm(4)[0] + 159, "m")
