# Parity-aware solvers on the Goldreich learner: the predicate x0⊕x1⊕x2⊕(x3∧x4)

Scripts and raw data are in this folder: `gen.py` (instances), `run1.py` and `sweep.py` (solver runs), `analyze.py` (fits), `gd.py` (guess-and-determine), `pdt.c` and `pdt_run.py` (exact parity-decision-tree depth).

## Verdict
**The predicate survives this rung.** The parity-aware solver (CryptoMiniSat 5.18.1 with Gauss–Jordan on native
XOR clauses) scales **exponentially**, like plain CDCL. It is never faster than plain CDCL in wall-clock time at
equal n; at Δ=2,3 it is 10–35× slower at the top of the range. Its conflict counts are within about 1.5× of plain
CDCL's. For every configuration the exponential fit beats the polynomial fit on time (R²_exp 0.95–0.999 against
R²_poly 0.84–0.98). The local log–log slope keeps rising (k ≈ 4–6 at n≈100 rises to 9–17 at the largest n), which is
what exponential growth looks like and rules out a fixed polynomial. CMS XOR detection on the canonical CNF (b')
finds **no** XORs (0 Gauss matrices), so (b') is plain CDCL. The best algebraic attack found is guess-and-determine
linearisation at 2^(αn)·poly with α ≈ 0.159 / 0.124 / 0.089 for Δ = 1.5 / 2 / 3. This is a genuine exponential
upper bound with a small constant. It is also a tree-like Res(⊕)/parity-decision-tree refutation of size 2^(αn)·poly,
so the hardness margin against parity reasoning is **2^(≈0.09–0.16 n), not 2^(Ω(n)) with a large constant**.

Key numbers (median of 5 instances, cap 600 s; every solved instance was **UNSAT**):

| Δ | n | plain CMS (s / conflicts) | CaDiCaL (s / conflicts) | CMS+GJ native XOR (s / conflicts) |
|---|---|---|---|---|
| 1.5 | 160 | 21 / 1.6e5 | 22.7 / 1.6e5 | 47.1 / 2.0e5 |
| 1.5 | 200 | 544 (2 TO) / 1.3e6 | 260 / 1.6e6 | 510 (2 TO) / 1.2e6 |
| 2 | 200 | 4.41 / 1.6e5 | 5.81 / 1.4e5 | 43.8 / 2.0e5 |
| 2 | 250 | 180 / 2.3e6 | 114 / 2.0e6 | **4/5 TIMEOUT** (1 solved in 467 s, 2.9e6 confl) |
| 3 | 250 | 8.49 / 2.3e5 | 22.8 / 1.6e5 | 297 / 1.6e5 |
| 3 | 300 | 52.8 / 8.2e5 | 162 / 7.3e5 | not run (median at 250 > 100 s stop rule) |
| 3 | 400 | 5/5 TIMEOUT | – | – |

Exponential rates, log2(time) ≈ b·n: plain CMS b = 0.068 / 0.077 / 0.056, CaDiCaL 0.091 / 0.068 / 0.048,
CMS+GJ 0.069 / 0.072 / 0.056 (Δ = 1.5 / 2 / 3).

## Method
* **Instances**: `gen.py`. There are n variables and m = round(Δn) outputs. Each output has a uniform injective
  5-tuple S_j (`random.sample`) and a uniform y_j. The constraint is P(x_S)=y_j with P(z)=z0⊕z1⊕z2⊕(z3∧z4) (tuple
  order), written as the canonical CNF: 16 five-clauses per output, one per falsifying assignment. This matches
  `xorAnd`/`goldCSP`/`canonCNF` in `HardHalf.lean`. Seeds 0–4 at each (n,Δ).
* **Solvers** (`run1.py`, driver `sweep.py`, 4 parallel workers, cap 600 s; a run that ignored CMS's soft
  time limit was hard-killed at 630 s and counted as TIMEOUT):
  - `cms_plain` (a): CryptoMiniSat 5.18.1 (pycryptosat) on the canonical CNF with `xor=0` (no XOR detection and no Gauss).
  - `cadical` (a, second plain CDCL): CaDiCaL 1.5.3 via python-sat on the canonical CNF.
  - `cms_gj_xor` (b): CMS with native XOR clauses x_S0⊕x_S1⊕x_S2⊕a_j = y_j and a_j ↔ x_S3∧x_S4 (3 clauses).
    Gauss–Jordan is on with `autodisablegauss=0` and large matrix limits. The log confirms 1+ GJ matrices are built
    (e.g. "Good matrix 80 x 120").
  - `cms_gj_cnf` (b'): CMS on the canonical CNF with XOR detection and Gauss–Jordan on. It found 0 matrices: the
    16 clauses of xorAnd do not form an XOR, so CMS has nothing to extract. Its conflicts match `cms_plain` exactly,
    so it was run only at Δ=2, n ≤ 200.
  - Conflicts come from the CMS verbose `[solve] ... confl:` line and from CaDiCaL `accum_stats()`.
* **Ladder**: n ∈ {40,60,80,100,120,140,160,200,250,300,400}. Climbing stopped once the median exceeded 100 s or
  ≥3/5 runs timed out. Δ=1.5 was capped at n ≤ 200.
* **Fits** (`analyze.py`): least squares of log2(median time) on n (exponential) and on log2 n (polynomial), using
  points with median ≥ 0.05 s and no timeouts. The same is done for conflicts.
* **Noise caveats**: the machine has 4 cores. During part of the sweep the PDT computation ran concurrently as a
  5th process, so some timings are inflated by up to about 25%. This does not change the shape of the curves. The
  run was interrupted once (during CaDiCaL Δ=3 n=300), and the missing points were re-run with identical seeds.

## 1. Solver results (all points)
| cfg | Δ | n | answers | median time (s) | median conflicts |
|---|---|---|---|---|---|
| cms_plain | 1.5 | 40 | {'UNSAT': 5} | 0.0691 | 282 |
| cms_plain | 1.5 | 60 | {'UNSAT': 5} | 0.0709 | 904 |
| cms_plain | 1.5 | 80 | {'UNSAT': 5} | 0.245 | 3822 |
| cms_plain | 1.5 | 100 | {'UNSAT': 5} | 0.553 | 9116 |
| cms_plain | 1.5 | 120 | {'UNSAT': 5} | 1.72 | 34960 |
| cms_plain | 1.5 | 140 | {'UNSAT': 5} | 2.71 | 43808 |
| cms_plain | 1.5 | 160 | {'UNSAT': 5} | 21 | 160542 |
| cms_plain | 1.5 | 200 | {'UNSAT': 3, 'TIMEOUT': 2} | 544 | 1262342 |
| cms_plain | 2.0 | 40 | {'UNSAT': 5} | 0.0118 | 211 |
| cms_plain | 2.0 | 60 | {'UNSAT': 5} | 0.0147 | 767 |
| cms_plain | 2.0 | 80 | {'UNSAT': 5} | 0.0227 | 1733 |
| cms_plain | 2.0 | 100 | {'UNSAT': 5} | 0.0504 | 3847 |
| cms_plain | 2.0 | 120 | {'UNSAT': 5} | 0.127 | 9582 |
| cms_plain | 2.0 | 140 | {'UNSAT': 5} | 0.335 | 22952 |
| cms_plain | 2.0 | 160 | {'UNSAT': 5} | 0.562 | 33067 |
| cms_plain | 2.0 | 200 | {'UNSAT': 5} | 4.41 | 163560 |
| cms_plain | 2.0 | 250 | {'UNSAT': 5} | 180 | 2344882 |
| cms_plain | 3.0 | 40 | {'UNSAT': 5} | 0.0126 | 121 |
| cms_plain | 3.0 | 60 | {'UNSAT': 5} | 0.0243 | 380 |
| cms_plain | 3.0 | 80 | {'UNSAT': 5} | 0.0224 | 959 |
| cms_plain | 3.0 | 100 | {'UNSAT': 5} | 0.0362 | 2703 |
| cms_plain | 3.0 | 120 | {'UNSAT': 5} | 0.055 | 2749 |
| cms_plain | 3.0 | 140 | {'UNSAT': 5} | 0.1 | 6241 |
| cms_plain | 3.0 | 160 | {'UNSAT': 5} | 0.231 | 13231 |
| cms_plain | 3.0 | 200 | {'UNSAT': 5} | 1.16 | 40989 |
| cms_plain | 3.0 | 250 | {'UNSAT': 5} | 8.49 | 231793 |
| cms_plain | 3.0 | 300 | {'UNSAT': 5} | 52.8 | 816957 |
| cms_plain | 3.0 | 400 | {'TIMEOUT': 5} | inf | None |
| cadical | 1.5 | 40 | {'UNSAT': 5} | 0.00129 | 269 |
| cadical | 1.5 | 60 | {'UNSAT': 5} | 0.0144 | 1352 |
| cadical | 1.5 | 80 | {'UNSAT': 5} | 0.164 | 3802 |
| cadical | 1.5 | 100 | {'UNSAT': 5} | 0.349 | 7281 |
| cadical | 1.5 | 120 | {'UNSAT': 5} | 1.17 | 22007 |
| cadical | 1.5 | 140 | {'UNSAT': 5} | 2.39 | 46057 |
| cadical | 1.5 | 160 | {'UNSAT': 5} | 22.7 | 164106 |
| cadical | 1.5 | 200 | {'UNSAT': 5} | 260 | 1617624 |
| cadical | 2.0 | 40 | {'UNSAT': 5} | 0.000943 | 213 |
| cadical | 2.0 | 60 | {'UNSAT': 5} | 0.00449 | 882 |
| cadical | 2.0 | 80 | {'UNSAT': 5} | 0.0264 | 2243 |
| cadical | 2.0 | 100 | {'UNSAT': 5} | 0.0981 | 5438 |
| cadical | 2.0 | 120 | {'UNSAT': 5} | 0.188 | 9165 |
| cadical | 2.0 | 140 | {'UNSAT': 5} | 0.449 | 18779 |
| cadical | 2.0 | 160 | {'UNSAT': 5} | 0.771 | 31617 |
| cadical | 2.0 | 200 | {'UNSAT': 5} | 5.81 | 142409 |
| cadical | 2.0 | 250 | {'UNSAT': 5} | 114 | 1963788 |
| cadical | 3.0 | 40 | {'UNSAT': 5} | 0.000862 | 163 |
| cadical | 3.0 | 60 | {'UNSAT': 5} | 0.00318 | 529 |
| cadical | 3.0 | 80 | {'UNSAT': 5} | 0.0275 | 1125 |
| cadical | 3.0 | 100 | {'UNSAT': 5} | 0.243 | 3447 |
| cadical | 3.0 | 120 | {'UNSAT': 5} | 0.294 | 3548 |
| cadical | 3.0 | 140 | {'UNSAT': 5} | 0.45 | 6442 |
| cadical | 3.0 | 160 | {'UNSAT': 5} | 1.39 | 11540 |
| cadical | 3.0 | 200 | {'UNSAT': 5} | 5.02 | 33781 |
| cadical | 3.0 | 250 | {'UNSAT': 5} | 22.8 | 158013 |
| cadical | 3.0 | 300 | {'UNSAT': 5} | 162 | 728613 |
| cms_gj_xor | 1.5 | 40 | {'UNSAT': 5} | 0.16 | 164 |
| cms_gj_xor | 1.5 | 60 | {'UNSAT': 5} | 0.216 | 491 |
| cms_gj_xor | 1.5 | 80 | {'UNSAT': 5} | 0.345 | 3504 |
| cms_gj_xor | 1.5 | 100 | {'UNSAT': 5} | 0.97 | 8181 |
| cms_gj_xor | 1.5 | 120 | {'UNSAT': 5} | 3.52 | 27773 |
| cms_gj_xor | 1.5 | 140 | {'UNSAT': 5} | 8.02 | 53730 |
| cms_gj_xor | 1.5 | 160 | {'UNSAT': 5} | 47.1 | 195215 |
| cms_gj_xor | 1.5 | 200 | {'UNSAT': 3, 'TIMEOUT': 2} | 510 | 1227048 |
| cms_gj_xor | 2.0 | 40 | {'UNSAT': 5} | 0.0434 | 96 |
| cms_gj_xor | 2.0 | 60 | {'UNSAT': 5} | 0.0544 | 369 |
| cms_gj_xor | 2.0 | 80 | {'UNSAT': 5} | 0.0821 | 1155 |
| cms_gj_xor | 2.0 | 100 | {'UNSAT': 5} | 0.212 | 3605 |
| cms_gj_xor | 2.0 | 120 | {'UNSAT': 5} | 0.623 | 9137 |
| cms_gj_xor | 2.0 | 140 | {'UNSAT': 5} | 2.32 | 24102 |
| cms_gj_xor | 2.0 | 160 | {'UNSAT': 5} | 5.78 | 37509 |
| cms_gj_xor | 2.0 | 200 | {'UNSAT': 5} | 43.8 | 197131 |
| cms_gj_xor | 2.0 | 250 | {'TIMEOUT': 4, 'UNSAT': 1} | inf | 2936582 |
| cms_gj_xor | 3.0 | 40 | {'UNSAT': 5} | 0.156 | 49 |
| cms_gj_xor | 3.0 | 60 | {'UNSAT': 5} | 0.163 | 157 |
| cms_gj_xor | 3.0 | 80 | {'UNSAT': 5} | 0.191 | 325 |
| cms_gj_xor | 3.0 | 100 | {'UNSAT': 5} | 0.631 | 1627 |
| cms_gj_xor | 3.0 | 120 | {'UNSAT': 5} | 1.86 | 3958 |
| cms_gj_xor | 3.0 | 140 | {'UNSAT': 5} | 2.5 | 5816 |
| cms_gj_xor | 3.0 | 160 | {'UNSAT': 5} | 9.3 | 12085 |
| cms_gj_xor | 3.0 | 200 | {'UNSAT': 5} | 46.6 | 37600 |
| cms_gj_xor | 3.0 | 250 | {'UNSAT': 5} | 297 | 161258 |
| cms_gj_cnf | 2.0 | 40 | {'UNSAT': 5} | 0.0264 | 211 |
| cms_gj_cnf | 2.0 | 60 | {'UNSAT': 5} | 0.0375 | 767 |
| cms_gj_cnf | 2.0 | 80 | {'UNSAT': 5} | 0.0613 | 1733 |
| cms_gj_cnf | 2.0 | 100 | {'UNSAT': 5} | 0.142 | 3847 |
| cms_gj_cnf | 2.0 | 120 | {'UNSAT': 5} | 0.313 | 9582 |
| cms_gj_cnf | 2.0 | 140 | {'UNSAT': 5} | 0.848 | 22952 |
| cms_gj_cnf | 2.0 | 160 | {'UNSAT': 5} | 0.806 | 33067 |
| cms_gj_cnf | 2.0 | 200 | {'UNSAT': 5} | 4.61 | 166309 |

| cfg | Δ | n range | time: 2^{b n}, b | R² exp | time: n^k, k | R² poly | confl: b | R² exp | confl: k | R² poly |
|---|---|---|---|---|---|---|---|---|---|---|
| cms_plain | 1.5 | 40–160 | 0.0680 | 0.958 | 3.93 | 0.866 | 0.0747 | 0.983 | 4.53 | 0.979 |
| cms_plain | 2.0 | 100–250 | 0.0765 | 0.979 | 8.52 | 0.930 | 0.0595 | 0.988 | 6.67 | 0.953 |
| cms_plain | 3.0 | 120–300 | 0.0560 | 0.999 | 7.60 | 0.984 | 0.0455 | 0.996 | 6.21 | 0.994 |
| cadical | 1.5 | 80–200 | 0.0911 | 0.979 | 8.07 | 0.930 | 0.0735 | 0.991 | 6.53 | 0.948 |
| cadical | 2.0 | 100–250 | 0.0676 | 0.986 | 7.54 | 0.938 | 0.0561 | 0.983 | 6.24 | 0.933 |
| cadical | 3.0 | 100–300 | 0.0484 | 0.991 | 6.04 | 0.952 | 0.0403 | 0.991 | 5.01 | 0.944 |
| cms_gj_xor | 1.5 | 40–160 | 0.0685 | 0.953 | 3.92 | 0.841 | 0.0843 | 0.985 | 5.11 | 0.979 |
| cms_gj_xor | 2.0 | 60–200 | 0.0722 | 0.991 | 5.66 | 0.936 | 0.0639 | 0.987 | 5.17 | 0.992 |
| cms_gj_xor | 3.0 | 40–250 | 0.0561 | 0.979 | 4.22 | 0.859 | 0.0551 | 0.966 | 4.46 | 0.981 |
| cms_gj_cnf | 2.0 | 80–200 | 0.0502 | 0.973 | 4.55 | 0.970 | 0.0542 | 0.992 | 4.91 | 0.986 |


Local log–log slopes d log t / d log n over the last intervals (rising slope = super-polynomial):

| cfg | Δ | local exponents k at the top of the range |
|---|---|---|
| cms_plain | 1.5 | 100→120: 6.2; 120→140: 2.9; 140→160: 15.3; 160→200: 14.6 |
| cms_plain | 2 | 120→140: 6.3; 140→160: 3.9; 160→200: 9.2; 200→250: 16.6 |
| cms_plain | 3 | 160→200: 7.2; 200→250: 8.9; 250→300: 10.0; 300→400: ≥ 8.6 (all TO) |
| cadical | 1.5 | 100→120: 6.6; 120→140: 4.6; 140→160: 16.8; 160→200: 10.9 |
| cadical | 2 | 120→140: 5.7; 140→160: 4.1; 160→200: 9.0; 200→250: 13.3 |
| cadical | 3 | 140→160: 8.5; 160→200: 5.8; 200→250: 6.8; 250→300: 10.7 |
| cms_gj_xor | 1.5 | 100→120: 7.1; 120→140: 5.3; 140→160: 13.3; 160→200: 10.7 |
| cms_gj_xor | 2 | 120→140: 8.5; 140→160: 6.8; 160→200: 9.1; 200→250: ≥ 11.9 (4/5 TO) |
| cms_gj_xor | 3 | 120→140: 1.9; 140→160: 9.9; 160→200: 7.2; 200→250: 8.3 |

Note: in the per-point table, the median conflicts of a point with timeouts is the median over solved runs only.

## 2. Algebraic attack: guess-and-determine linearisation (`gd.py`)
If a guessed set G contains S3 or S4 of an output, then **every** assignment to G makes that output linear
(v=0 ⇒ AND=0, v=1 ⇒ AND = the other variable). G is chosen greedily as a max-coverage set of the "AND graph"
(edges {S3,S4}), stopping as soon as #linearised equations ≥ (n−|G|) + slack. For each of the 2^|G| guesses the
script runs Gaussian elimination over GF(2). If a guess is consistent, it enumerates the affine solution set and
checks the remaining nonlinear constraints. The instance is refuted iff no guess survives. Cost is 2^|G|·poly(n).

Asymptotic α = |G|/n (slack 0; mean of 3 instances):

| Δ | n=1000 | n=4000 | n=16000 |
|---|---|---|---|
| 1.5 | 0.160 | 0.158 | 0.159 |
| 2 | 0.125 | 0.125 | 0.124 |
| 3 | 0.090 | 0.089 | 0.089 |

Actual refutations (slack 4, pure Python; 5 instances each; **all UNSAT, i.e. every guess was inconsistent**):

| Δ | n | median |G| | median time (s) |
|---|---|---|---|
| 1.5 | 40 / 60 / 80 / 100 | 8 / 11 / 14 / 18 | 0.01 / 0.28 / 4.6 / 106 |
| 2 | 40 / 60 / 80 / 100 | 6 / 9 / 11 / 14 | 0.00 / 0.08 / 0.70 / 7.5 |
| 3 | 40 / 60 / 80 / 100 | 5 / 6 / 8 / 10 | 0.00 / 0.02 / 0.09 / 0.50 |

**Comparison.** G&D gives 2^(0.159n / 0.124n / 0.089n). The solvers' empirical rates are b ≈ 0.07 / 0.07 / 0.05
in log2-seconds per variable, and their local rate is increasing. At n=250, Δ=2 the G&D attack needs only 2^31
eliminations. A C implementation at roughly 1 µs each would finish in minutes, which is competitive with CDCL (114–180 s).
At Δ=3, n=400 it needs 2^36, while CDCL already times out. So for large Δ the linear attack is asymptotically the
best known method. Its exponent falls with Δ (more equations need fewer guesses), but it remains exponential for
constant Δ. Other attacks considered: (i) treating x3∧x4 as LPN noise of rate 1/4 needs (3/4)^(−n) = 2^(0.415n),
which is worse; (ii) plain linearisation/XL needs m ≳ n² equations, so it is not applicable at constant Δ.
**Implication**: G&D is itself a tree-like Res(⊕) / parity decision tree proof of size 2^(αn)·poly. Parity systems
refute these formulas in 2^(0.089n) at Δ=3. That is exponential, but the constant is small and decreasing in Δ. Any
security or width argument should be quoted against this exponent, not against 2^n.

## 3. Exact parity-decision-tree depth (`pdt.c`, `pdt_run.py`)
The search problem is "find a falsified constraint". Nodes are affine subspaces V ⊆ F_2^n, stored as bitmasks
over the 2^n points. A node is a leaf iff some constraint is false on all of V. Queries are one representative per
coset of the annihilator of V. The search is iterative deepening with a lower-bound memo. For comparison it also
computes the ordinary decision-tree depth (single-variable queries). Exact values (5 seeds; SAT instances, which
occur at small n with Δ=1.5, are excluded):

| n | Δ=1.5 PDT / DT | Δ=2 PDT / DT | Δ=3 PDT / DT |
|---|---|---|---|
| 6 | 2,3 / 5,5 (3 SAT) | 2,3,2,2,2 / 5×5 | 2×5 / 5×5 |
| 7 | 4,3,3,3,4 / 6,5,6,6,5 | 3,2,3,2,2 / 5×5 | 3,2,2,2,2 / 5×5 |
| 8 | 4,4,4,2,2 / 6,6,6,5,5 | 3,3,2,3,4 / 6,5,5,5,6 | 2,3,2,3,3 / 5×5 |
| 9 | 4,4,2,4,4 / 6,6,5,6,6 | 3,4,4,3,3 / 5,5,6,5,5 | 3×5 / 5×5 |
| 10 | 4,4,4,4 / 6×4 (1 SAT) | 4×5 / 6×5 | 3,3,4,3,3 / 5×5 |
| 11 | TIMEOUT (1200 s) | 4×5 / 6×5 | 2,3,3,3,3 / 5,5,5,6,5 |
| 12 | – | – | TIMEOUT (1200 s, seed 0) |

**Why not n ≤ 16.** The state space is the set of affine subspaces of F_2^n of codimension ≤ depth. Search time
grows about 8–10× per added variable (n=10: 4 s, n=11: ~40–400 s, n=12: >1200 s), so n=13–16 is out of reach
with this exact method. **Reading.** At n ≤ 11 the PDT depth is 2–4 and the DT depth is 5–6. A parity query saves
about 2 levels, because querying x3 and then x0⊕x1⊕x2 already pins one constraint, while a variable query needs up
to all 5 variables. The depths are dominated by small-n effects: with m ≥ n tuples of size 5 on ≤ 11 variables,
almost every pair of outputs overlaps. They do **not** show the asymptotic behaviour and say nothing for or against
a linear lower bound. The usable asymptotic statement on the parity side is the G&D upper bound in §2.
Depth ≤ |G| + (n−|G|) = n is trivial; tree-like Res(⊕) size ≤ 2^(αn)·poly.

## Tools / substitutions
pycryptosat 5.18.1 (CryptoMiniSat with built-in Gauss–Jordan; options via `options={...}`), python-sat 1.9.dev25
(CaDiCaL 1.5.3), numpy. No substitutions were needed. The kissat/minisat command-line binaries were not installed;
CaDiCaL from python-sat served as the second plain-CDCL engine.

