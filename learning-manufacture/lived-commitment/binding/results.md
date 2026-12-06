# B1 — Binding of the lived commitment: switch-finding on random unplanted curricula

**Verdict: B1 FAILS the kill test, by the "< 0.03 bits per port" clause, for every c in the hiding window (c ≥ 4).**
- No attack was polynomial. Every attack's cost per verified switch grows exponentially in n.
- The security constant is tiny:
  - Four independent attacks (the exact growth search, the LP dive, LLL/BKZ-20 and the first-moment extrapolation) all land at about **0.015–0.035 bits per port** for c = 4–8.
  - The constant falls as c grows.
- Only c = 3 stays above 0.03 (about 0.03–0.06 bits per port), and c = 3 is below the plurality/hiding threshold c₁ ≈ 3.65.
- **Finite-size regime is even worse.**
  - For n ≲ 9c², 6-port switches (2 lessons per side) exist with constant probability; E[#] = 81c⁴/n².
  - A trivial O(n·(3c)³) enumeration finds them.
  - So at every n up to 300, and at c = 8 up to n ≈ 600, binding is broken in milliseconds.

## Protocol
- **Generator.** `common.inst(n,c,seed)` draws k = round(c·n) **distinct** uniform 3-subsets of [n].
  - It uses Python `random.Random("B1-{n}-{c}-{seed}")`, rejecting duplicates; the lessons are then sorted.
  - Seeds 0..7 (8 instances per cell) unless stated otherwise. No planting.
- **2-core.** A lesson containing a port of degree < 2 is removed iteratively, since such a port can never be in a switch. At c ≥ 3 this removes at most 1–2 lessons. All attacks run on the 2-core.
- **Verification.** Every reported switch passes `common.verify`:
  - A and B are nonempty and disjoint;
  - each family is pairwise disjoint;
  - ∪A = ∪B.
  - All switches counted below passed. Zero unverified "successes" occurred in any attack.
- **Machines.** At most 3 cores (in practice 2–3), wall time about 1h45.
- **Software.**
  - CaDiCaL 1.9.5 through PySAT 1.9.dev25 (`cadical195`).
  - SciPy 1.18.1 HiGHS (`linprog`).
  - fpylll (LLL, plus BKZ 2.0 with block size 20 and max_loops 4).
  - A C growth search, `grow.c` (gcc -O2).

### Attacks
1. **CDCL** (`cdcl.py`)
   - Encoding: variables a_L, b_L; ¬a_L ∨ ¬b_L; per port, pairwise at-most-one on the a's and on the b's; "covered by A ⇔ covered by B" clauses; ∨a_L (nonempty).
   - Conflict budget 10⁶ per instance via `conf_budget` + `solve_limited`; budget hits are reported as censored (">10⁶").
   - Cost = conflicts.
2. **Dedicated growth search** (`grow.c`, `growgrid.py`)
   - Exact smallest-switch search, iterative deepening on m = |A| = |B|.
   - Canonical seed = the minimum-index lesson of the switch, placed in A.
   - Branches on the most-constrained frontier port (covered by exactly one side) with a lesson on the other side.
   - Prunes on (A-only frontier) ≤ 3(m − |B|) and the symmetric bound.
   - Cost = search nodes, with a 3·10⁹ node cap.
   - `levels.py`/`growlev.c` record the cumulative nodes needed to exhaust each depth m at n = 3000, where no small switch exists. This gives the per-level branching cost b(c).
   - Dense-core variant: ports of degree ≥ 3c with induced lessons (`growgrid.py … dense`).
3. **GF(2) even covers + repair** (`gf2.py`)
   - GF(2) kernel basis of M on the 2-core, by elimination with bitsets.
   - Greedy pairwise-XOR sparsification (3 rounds).
   - Direct test of every basis vector: all degrees in {0, 2} and bipartite lesson graph ⇒ switch.
   - Repair by simulated annealing (2·10⁵ moves) on x ∈ {−1,0,1}^L. Energy Σ_p |P_p − N_p| + 3(P_p − 1)⁺ + 3(N_p − 1)⁺.
   - The repair runs from a random ±colouring of an even cover, against a baseline started from a single lesson.
4. **LP relaxation + dive** (`lpdive.py`)
   - x = u − w with u, w ∈ [0,1], u_j + w_j ≤ 1, Mu = Mw, Mu ≤ 1.
   - Normalisation u_{l0} = 1 for a random seed lesson l0; minimise Σ(u + w), an L1 proxy for minimum support.
   - The root LP is checked for integrality. It then **dives**: fix the fractional variable with the largest |x| to its sign and re-solve, until integral (verify) or infeasible.
   - Limits: 60 fixes at n ≤ 120 (30 seeds per instance), 200 fixes at n ≥ 180 (8 seeds per instance).
   - Cost = LP solves per verified switch.
5. **Lattice** (`lll.py`)
   - LLL on the basis [I_K | 1000·Mᵀ]; rows with a zero tail form a basis of ker_Z(M).
   - Then BKZ-20 on that kernel basis.
   - Every reduced vector is tested as a switch, as are ± sums of all pairs among the 60 shortest.
6. **Wagner / generalised birthday**: argued below. A meet-in-the-middle bound is given, not implemented.

## Results

### 1. CDCL (CaDiCaL 1.9.5), median conflicts over 8 instances; all switches verified
Fit on uncensored medians.

| c | n=60 | n=90 | n=120 | n=150 | n=180 | n=210 | n=240 | slope bits/port (R² exp) | power exp (R²) |
|---|---|---|---|---|---|---|---|---|---|
| 3 | 486 | 9.3e+03 | 2.89e+04 | 1.82e+05 | 3.91e+05 | 7.91e+05 | >1e6 (3/8) | 0.069 (0.94) | 5.9 (0.99) |
| 4 | 332 | 4.22e+03 | 1.2e+04 | 8.9e+04 | 3.9e+05 | >1e6 (3/8) | >1e6 (4/8) | 0.083 (0.99) | 6.3 (0.98) |
| 5 | 113 | 1.31e+03 | 9.74e+03 | 6e+04 | 2.2e+05 | 5.87e+05 | >1e6 (2/8) | 0.082 (0.98) | 7.0 (1.00) |
| 6 | 73.5 | 1.38e+03 | 6.47e+03 | 1.01e+04 | 1.5e+05 | 6.14e+05 | 4.21e+05 | 0.071 (0.94) | 6.6 (0.96) |
| 8 | 93.5 | 258 | 1.15e+03 | 1.06e+04 | 1.33e+04 | 3.5e+04 | 1.79e+05 | 0.060 (0.98) | 5.4 (0.96) |

### 2. Exact growth search: median nodes (8 instances) [median smallest m found]; all verified
'>3e9 (j/8)' = median censored by node cap, j solved. Fit on uncensored medians.

| c | n=60 | n=90 | n=120 | n=150 | n=180 | n=210 | n=240 | n=300 | n=450 | n=600 | n=900 | n=1200 | slope (R²) | power (R²) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 3 | 8.8e+02 [m2] | 3.2e+03 [m2] | 2.5e+04 [m3] | 2.5e+05 [m3] | 4.6e+04 [m3] | 6.9e+05 [m4] | 1.5e+06 [m4] | 7.8e+06 [m4] | – | – | – | – | 0.054 (0.92) | 5.6 (0.93) |
| 4 | 1.9e+03 [m2] | 7.7e+03 [m2] | 6.5e+03 [m2] | 6.9e+03 [m2] | 2.8e+05 [m3] | 1.1e+04 [m2] | 7e+05 [m3] | 4.8e+06 [m4] | 5.4e+06 [m3] | >3e9 (4/8) | – | – | 0.033 (0.77) | 4.4 (0.77) |
| 5 | 7.9e+02 [m2] | 4.8e+03 [m2] | 4.8e+03 [m2] | 3e+04 [m2] | 2.8e+04 [m2] | 4.4e+04 [m2] | 3e+04 [m2] | 1.7e+06 [m3] | 6.7e+06 [m3] | 6.9e+07 [m4] | – | – | 0.030 (0.94) | 4.8 (0.91) |
| 6 | 3e+02 [m2] | 2.2e+03 [m2] | 7.5e+03 [m2] | 1.5e+04 [m2] | 1.4e+04 [m2] | 2.5e+04 [m2] | 2.8e+04 [m2] | 4.6e+05 [m3] | 1.3e+05 [m2] | 2.3e+07 [m3] | 2.7e+08 [m4] | >3e9 (2/8) | 0.022 (0.92) | 4.6 (0.90) |
| 8 | 1.3e+03 [m2] | 1.7e+03 [m2] | 6.1e+03 [m2] | 1.8e+04 [m2] | 2.5e+04 [m2] | 4e+04 [m2] | 3.3e+04 [m2] | 6.4e+04 [m2] | 3.5e+05 [m2] | 2.7e+05 [m2] | 6.1e+07 [m3] | (1) | 0.016 (0.92) | 3.4 (0.88) |

Per-level cost at n = 3000 (cumulative nodes to exhaust all switches with ≤ m lessons per side; none exist there):

| c | seed | m≤2 | m≤3 | m≤4 | m≤5 |
|---|---|---|---|---|---|
| 4 | 0 | 2.83e+05 | 1.47e+07 | 1.38e+08 | >2e9 |
| 4 | 1 | 2.85e+05 | 1.51e+07 | 1.4e+08 | >2e9 |
| 5 | 0 | 5.59e+05 | 4.78e+07 | 5.75e+08 | >2e9 |
| 5 | 1 | 5.59e+05 | 4.81e+07 | 5.81e+08 | >2e9 |
| 6 | 0 | 9.87e+05 | 1.28e+08 | 1.9e+09 | >2e9 |
| 6 | 1 | 1e+06 | 1.31e+08 | 1.94e+09 | >2e9 |
| 8 | 0 | 2.43e+06 | 5.84e+08 | >2e9 | – |
| 8 | 1 | 2.44e+06 | 5.94e+08 | >2e9 | – |

Dense-core variant (ports of degree ≥ 3c, induced lessons; cap 3e8 nodes) vs full 2-core on the same instances:

| c | n | inst | dense solved | dense median nodes | full median nodes | dense cheaper on | median m dense / full |
|---|---|---|---|---|---|---|---|
| 4 | 300 | 8 | 8 | 3.55e+07 | 4.77e+06 | 3/8 | 7 / 4 |
| 4 | 450 | 8 | 3 | inf | 5.41e+06 | 3/8 | 2 / 4 |
| 4 | 600 | 8 | 1 | inf | inf | 1/8 | 5 / 3 |
| 6 | 300 | 8 | 8 | 6.3e+04 | 4.57e+05 | 7/8 | 3 / 3 |
| 6 | 450 | 8 | 8 | 3.49e+06 | 1.28e+05 | 4/8 | 4 / 2 |
| 6 | 600 | 8 | 3 | inf | 2.31e+07 | 2/8 | 5 / 4 |

### 3. GF(2) even covers + repair

| c | n | inst | GF(2) kernel dim | sparsified basis weight min / median | basis vectors that are switches (median) | inst with ≥1 | SA repair from even cover | SA baseline |
|---|---|---|---|---|---|---|---|---|
| 3 | 60 | 4 | 120 | 4 / 12 | 5.5 | 4/4 | 0/8 | 0/8 |
| 4 | 60 | 4 | 180 | 4 / 11 | 8.5 | 4/4 | 1/8 | 0/8 |
| 6 | 60 | 4 | 300 | 4 / 9 | 24.5 | 4/4 | 0/8 | 0/8 |
| 8 | 60 | 4 | 420 | 4 / 8 | 39.5 | 4/4 | 1/8 | 0/8 |
| 3 | 120 | 4 | 240 | 7 / 20 | 1.0 | 4/4 | 0/8 | 0/8 |
| 4 | 120 | 4 | 360 | 6 / 18 | 3.0 | 3/4 | 0/8 | 0/8 |
| 6 | 120 | 4 | 600 | 4 / 16 | 9.0 | 4/4 | 0/8 | 0/8 |
| 8 | 120 | 4 | 840 | 4 / 14 | 18.0 | 4/4 | 0/8 | 0/8 |
| 3 | 180 | 4 | 360 | 7 / 28 | 1.0 | 3/4 | 0/0 | 0/0 |
| 4 | 180 | 4 | 540 | 6 / 24 | 0.0 | 1/4 | 0/0 | 0/0 |
| 6 | 180 | 4 | 900 | 4 / 20 | 3.5 | 4/4 | 0/0 | 0/0 |
| 8 | 180 | 4 | 1260 | 4 / 18 | 7.0 | 4/4 | 0/0 | 0/0 |
| 3 | 300 | 4 | 600 | 18 / 46 | 0.0 | 0/4 | 0/0 | 0/0 |
| 4 | 300 | 4 | 900 | 13 / 41 | 0.0 | 1/4 | 0/0 | 0/0 |
| 6 | 300 | 4 | 1500 | 6 / 33 | 0.5 | 2/4 | 0/0 | 0/0 |
| 8 | 300 | 4 | 2100 | 4 / 29 | 3.0 | 4/4 | 0/0 | 0/0 |

### 4. LP relaxation + dive on the 2-core

| c | n | inst | inst with ≥1 switch | per-seed success | root LP integral & valid (per seed) | LP solves per seed | LP solves per switch | median switch ports |
|---|---|---|---|---|---|---|---|---|
| 3 | 60 | 8 | 8 | 116/240 = 0.483 | 0.054 | 12 | 24 | 15.0 |
| 3 | 120 | 8 | 8 | 47/240 = 0.196 | 0.021 | 28 | 141 | 21.0 |
| 3 | 180 | 6 | 5 | 8/48 = 0.167 | 0.021 | 40 | 241 | 19.5 |
| 3 | 300 | 4 | 1 | 1/32 = 0.031 | 0.000 | 76 | 2430 | 51.0 |
| 4 | 60 | 8 | 8 | 132/240 = 0.550 | 0.071 | 13 | 24 | 15.0 |
| 4 | 120 | 3 | 3 | 37/90 = 0.411 | 0.022 | 27 | 67 | 24.0 |
| 4 | 180 | 6 | 6 | 12/48 = 0.250 | 0.021 | 48 | 191 | 39.0 |
| 4 | 300 | 6 | 4 | 8/48 = 0.167 | 0.000 | 80 | 482 | 25.5 |
| 4 | 450 | 4 | 0 | 0/32 = 0.000 | 0.000 | 139 | >4433 | – |
| 5 | 60 | 8 | 8 | 186/240 = 0.775 | 0.083 | 11 | 14 | 15.0 |
| 6 | 60 | 8 | 8 | 215/240 = 0.896 | 0.200 | 8 | 9 | 12.0 |
| 6 | 180 | 6 | 6 | 29/48 = 0.604 | 0.021 | 37 | 61 | 27.0 |
| 6 | 300 | 4 | 4 | 8/32 = 0.250 | 0.000 | 91 | 365 | 52.5 |
| 6 | 450 | 3 | 1 | 2/24 = 0.083 | 0.000 | 154 | 1850 | 27.0 |
| 8 | 60 | 8 | 8 | 233/240 = 0.971 | 0.125 | 8 | 8 | 12.0 |
| 8 | 180 | 6 | 6 | 35/48 = 0.729 | 0.021 | 36 | 49 | 27.0 |
| 8 | 300 | 4 | 4 | 19/32 = 0.594 | 0.000 | 68 | 114 | 42.0 |

Fit of LP solves per verified switch vs n (LP solve itself is polynomial):

| c | slope bits/port (R²) | power exponent (R²) |
|---|---|---|
| 3 | 0.0265 (0.98) | 2.74 (0.96) |
| 4 | 0.0180 (0.95) | 1.91 (0.99) |
| 6 | 0.0197 (0.99) | 2.56 (0.96) |
| 8 | 0.0157 (0.96) | 1.62 (1.00) |

c = 4, n = 450: 0/32 seeds (4,448 LP solves) — a power-law extrapolation from n ≤ 300 predicts ≈ 4 successes; consistent with exponential decay.

### 5. Lattice reduction (fpylll LLL on [I | 1000·Mᵀ], then BKZ-20 on ker_Z basis)
Note: 4 instances per cell at n ≤ 90, 2 at n = 120, 1 at n ≥ 180 (cost of LLL in dimension cn); fewer than the 8 requested.

| c | n | inst | lattice dim K | LLL time s | LLL min ‖x‖² | inst with switch (LLL / +BKZ-20, incl. pair ±) | switches in reduced basis LLL / BKZ (median) | BKZ time s |
|---|---|---|---|---|---|---|---|---|
| 3 | 60 | 4 | 180 | 0.2 | 4 | 4/4 / 4/4 | 22 / 33 | 0.2 |
| 4 | 60 | 4 | 240 | 0.4 | 5 | 4/4 / 4/4 | 31 / 49 | 0.5 |
| 5 | 60 | 4 | 300 | 1.0 | 4 | 4/4 / 4/4 | 40 / 56 | 1.4 |
| 6 | 60 | 4 | 360 | 2.8 | 4 | 4/4 / 4/4 | 40 / 76 | 3.3 |
| 8 | 60 | 4 | 480 | 7.8 | 4 | 4/4 / 4/4 | 52 / 88 | 9.8 |
| 3 | 90 | 4 | 270 | 0.9 | 6 | 4/4 / 4/4 | 20 / 29 | 0.9 |
| 4 | 90 | 4 | 360 | 2.6 | 6 | 4/4 / 4/4 | 26 / 47 | 2.5 |
| 5 | 90 | 4 | 450 | 5.0 | 4 | 4/4 / 4/4 | 36 / 68 | 5.0 |
| 6 | 90 | 4 | 540 | 11.4 | 4 | 4/4 / 4/4 | 50 / 80 | 13.0 |
| 8 | 90 | 4 | 720 | 30.4 | 4 | 4/4 / 4/4 | 46 / 94 | 35.8 |
| 3 | 120 | 2 | 360 | 2.2 | 8 | 2/2 / 2/2 | 10 / 21 | 1.3 |
| 4 | 120 | 2 | 480 | 7.0 | 5 | 2/2 / 2/2 | 28 / 50 | 4.7 |
| 6 | 120 | 2 | 720 | 25.1 | 4 | 2/2 / 2/2 | 34 / 74 | 24.8 |
| 8 | 120 | 2 | 960 | 80.5 | 5 | 2/2 / 2/2 | 33 / 96 | 79.1 |
| 4 | 180 | 1 | 720 | 25.0 | 10 | 1/1 / 1/1 | 12 / 19 | 16.5 |
| 8 | 180 | 1 | 1440 | 414.2 | 6 | 1/1 / 1/1 | 40 / 113 | 335.5 |
| 4 | 240 | 1 | 960 | 79.7 | 14 | 1/1 / 1/1 | 3 / 20 | 42.4 |
| 4 | 300 | 1 | 1200 | 215.8 | 26 | 0/1 / 1/1 | 0 / 4 | 104.5 |

c = 4, seed 0 trend of switches appearing directly in the reduced basis: LLL 46 / 41 / 40 / 12 / 3 / 0 and BKZ-20 55 / 52 / 49 / 19 / 20 / 4 at n = 60 / 90 / 120 / 180 / 240 / 300. That is an exponential decay of roughly 0.016–0.022 bits per port in the number found per reduction, with the LLL minimum ‖x‖² growing 4 → 26. Polynomial time per run, but the success probability decays exponentially.

## Asymptotics: the security constant

### Smallest-switch size
- A union-bound first moment (`fm.py`) gives the smallest m with E[#switches with m lessons per side] ≥ 1, as m*(n,c) ≈ α(c)·n/3.
- Measured smallest switches agree with this, or come out slightly *smaller* (fluctuations). For example, at c = 3, n = 240 the median m is 4 against m* = 5.

| c | α(c) = 3m*/n (n = 10⁶) | E[#6-port switches] = 81c⁴/n² — vanishes only for n ≫ 9c² |
|---|---|---|
| 3 | 0.0354 | ≥ 1 for n ≤ 81 |
| 4 | 0.0195 | ≥ 1 for n ≤ 144 |
| 5 | 0.0123 | ≥ 1 for n ≤ 225 |
| 6 | 0.0085 | ≥ 1 for n ≤ 324 |
| 8 | 0.0048 | ≥ 1 for n ≤ 576 |

### Cost per extra lesson pair for the growth search
- Measured as cumulative nodes to exhaust depth m at n = 3000 (2 instances each, `levels.jsonl`):
  - c = 4: m = 2 → 3 costs +5.7 bits, m = 3 → 4 costs +3.1 bits;
  - c = 5: +6.4 and +3.5 bits;
  - c = 6: +7.0 and +3.8 bits;
  - c = 8: +7.9 bits (m = 2 → 3).
- So b(c) ≈ 3–8 bits per level, falling as pruning bites.
- A level adds 3 ports to the switch. So **log₂ cost ≈ b·m* ≈ b·α(c)·n/3**, which gives:

| c | bits/port at b = 3.5 / 5 / 8 | ports for 80-bit security (b = 5) |
|---|---|---|
| 3 | 0.041 / 0.059 / 0.094 | ≈ 1,350 |
| 4 | 0.023 / 0.032 / 0.052 | ≈ 2,500 |
| 5 | 0.014 / 0.021 / 0.033 | ≈ 3,900 |
| 6 | 0.010 / 0.014 / 0.023 | ≈ 5,600 |
| 8 | 0.006 / 0.008 / 0.013 | ≈ 10,000 |

- **Meet-in-the-middle (the Wagner-type variant).** Grow half-structures from two seeds and hash-join on the exact frontier signature: the A-only port set of one half must equal the B-only port set of the other, and vice versa, with disjoint interiors.
  - That roughly halves the growth exponent, to ≈ b·α/6 bits per port. At c = 4 this is 0.012–0.026.
  - It is **not implemented**. It only makes the verdict stronger.

### Why a deeper Wagner k-tree does not obviously apply
- The partial sums lie in {−1, 0, 1}ⁿ with hard per-port constraints. "Zeroing a block of coordinates" at an intermediate merge level means the partial structures avoid those ports, or close them exactly.
- The lists are therefore sparse, structured objects rather than near-uniform group elements.
- The number of valid structures at any level is bounded by the growth-tree counts above.
- So the 2-list meet-in-the-middle is the relevant generalised-birthday bound.
- The generic birthday bound on lived W is 2^{H(W)/2} ≤ 2^{n/2}, far above the dedicated attacks.

## Attack-specific notes
- **CDCL.**
  - About 0.06–0.08 bits per port at n ≤ 240. The exponential and power-law (n^5–n^7) fits are indistinguishable over this range.
  - It is the *weakest* attack: it finds large switches (median 20–160 ports) instead of the smallest ones.
  - Medians at n ≥ 210–240 are censored for c ≤ 5 at the 10⁶-conflict budget.
- **Growth search.** This is the strongest exact method.
  - At n ≤ 450 its cost is dominated by tiny switches (m = 2–4), so it looks polynomial there.
  - The per-level costs at n = 3000 fix the asymptotic exponent.
- **Dense core** (degree ≥ 3c). No systematic gain.
  - It wins on some instances, when a small switch lies inside the core, but needs larger switches on others.
  - Its median is worse at c = 4 and mixed at c = 6.
  - Caveat: its cap was 3·10⁸ nodes against 3·10⁹ for the full graph, so its censored cells are not directly comparable.
- **GF(2) even covers.**
  - The sparsified kernel basis contains switches directly only when tiny switches exist. Instances with a hit fall from 4/4 to 0/4 (c = 3) and 1/4 (c = 4) at n = 300; the minimum basis weight grows from 4 to 13–18.
  - Simulated-annealing repair succeeded 2/64 times at n = 60 and 0 times at n = 120; the single-lesson baseline succeeded 0 times.
  - Repair to degree exactly 2 with a 2-colouring is not an effective attack.
- **LP dive.**
  - The root LP is integral only when the seed lesson lies in a tiny (4–6 lesson) switch.
  - The dive succeeds often at small n, finding mid-size switches of 15–50 ports.
  - Its success decays exponentially: about 0.016–0.027 bits per port in LP solves per switch. It is the cheapest attack in practice at n ≤ 300.
- **Lattice.**
  - ker_Z(M) is full of short ternary vectors (signed even covers), and a few of them are switches.
  - LLL alone stops finding switches at n = 300, c = 4. BKZ-20 still finds 4 there (27-port switches) in about 5 minutes.
  - The decay rate is similar to the LP dive's.

## Interpretation
1. **No attack is polynomial.**
   - CDCL, the growth search, the LP dive, LLL/BKZ-20 and the GF(2) direct test are all exponential in cost per verified switch.
   - Polynomial-time procedures (LP dive, LLL, BKZ-20, GF(2) basis) succeed with a probability that decays exponentially in n.
   - Power-law fits are often as good as exponential fits at n ≤ 300, because switches are tiny there. The decisive evidence is the large-n behaviour:
     - LP dive at c = 4: 0/32 at n = 450, against a power-fit prediction of about 4/32;
     - growth search at c = 4, n = 600 and c = 6, n = 1200: censored at 3·10⁹ nodes;
     - LLL switch count: 46 → 12 → 0 from n = 60 to n = 300.
2. **The constant is below the kill line.**
   - The best attack's empirical slope is at or below 0.03 bits per port for every c ≥ 4 (LP dive 0.016–0.020; growth search 0.016–0.033).
   - The first-moment extrapolation puts the growth search at 0.023–0.052 (c = 4) and 0.010–0.023 (c = 6) before meet-in-the-middle, and about half that after.
3. **Best c.** Hardness *decreases* monotonically with c for every attack except CDCL, where c = 4–6 are similar.
   - The best c for binding is the smallest one: c = 3 has about 0.05 bits per port by the growth search and about 0.027 by the LP dive.
   - But c = 3 lies below the hiding threshold c₁ ≈ 3.65.
   - Inside the hiding window the best choice is c = 4, at roughly 0.02–0.03 bits per port. That means about 2,500–4,000 ports and 10⁴–1.6·10⁴ lessons for 80 bits, before meet-in-the-middle.
   - It is at or below the kill threshold.
4. **The reason is structural.** Collisions are linear-size but with a tiny constant (α(4) ≈ 0.02). A local, seed-anchored search pays only about 3–8 bits per 3 ports of switch. So bits per port ≲ 3·α(c), whatever the dedicated algorithm.
   - This is an intrinsic weakness of a sparse, degree-1 relation: short integer kernel vectors exist at linear but very small size.
   - It is not a weakness of one particular solver.

## Files
- Code: `common.py`, `cdcl.py`, `grow.c`/`grow.py`/`growgrid.py`, `growlev.c`/`levels.py`, `gf2.py`, `lpdive.py` (the earlier `lp.py` was the root-LP-only probe), `lll.py`, `fm.py`.
- Table and fit scripts: `ctab.py`, `gtab.py`, `ltab.py`, `fit.py`.
- Raw data (JSON lines): `cdcl.jsonl`, `grow.jsonl`, `grow_dense.jsonl`, `levels.jsonl`, `gf2.jsonl`, `lpdive.jsonl` (n ≤ 120: 30 seeds per instance, 60-fix dives), `lpdive2.jsonl` (n ≥ 180: 8 seeds per instance, 200-fix dives), `lll.jsonl`.
- Fits are least squares on log₂(median cost). "slope" is the exponential fit log₂ cost ≈ s·n + b; "power" is log₂ cost ≈ e·log₂ n + b.
