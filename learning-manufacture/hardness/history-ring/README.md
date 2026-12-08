# The history ring: conflict zeros do not raise the polynomial-calculus degree

Date: 2026-12-07. Exact computations over F2 and F3. Every number below comes from the files in `results/`.

## Question

Under the guarded law a lesson is written only if its ports are silent, so the first writer wins: two lessons that share a port never both appear in a history. In the plain Boolean encoding of exact cover this is a consequence of the point axioms. In the **history ring** it is built in: two conflicting writers multiply to zero, x_a·x_b = 0. The monomials that survive are the faces of the conflict complex (sets of pairwise disjoint lessons, i.e. packings). This is the Stanley–Reisner ring of that complex.

The ring has fewer monomials than the cube. Its face count p_k per degree k rises up to a mode K* and then falls; the largest face has size ν. A degree lower bound in the ring would say something the cube does not only if refutations need a degree D at or above K*, where the ring's face count per degree stops growing.

**Does encoding first-writer-wins conflicts as zero products raise the polynomial-calculus degree D of a refutation, relative to the mode K*?**

Kill criterion, fixed before the runs: if D/K* stays below 1 and decreases as the instances grow, the history ring is closed.

## Verdict

**Closed.** D stays at 2–3 while K* grows linearly in m. Every finished instance has D/K* ≤ 0.5, and the ratio decreases with m. The reason is exact: the conflict zeros are already derivable at degree 2 from the Boolean encoding, so the ring and the cube have the same derivable space, degree by degree, up to D.

## Protocol

**Instances: far forgeries of the natural key** (`gen.py forge n 3 t seed`, model in `ec.py`).
- n ports, k = 3n random triples in random order; the greedy run writes a maximal packing P with union W.
- Forgery target W′: t = n/3 valid swaps W → W − a + b, each keeping W′ public-valid (every triple meets W′, every port of W′ lies in a triple inside W′).
- An instance is kept only if it is **clean**: no mod-q certificate for q ≤ 13, no lattice certificate, and the LP relaxation is feasible. So no cheap certificate refutes it, and D ≥ 2.
- Formula: exact cover of W′ by the triples inside W′. Variables are the triples; one axiom Σ_{e∋v} x_e − 1 per port v of W′; conflicts are pairs of triples that share a port.
- n = 40, 62, 75, 120 give m = |W′| ≈ 31, 50, 57, 96.

**Exact PC degree D** (`srpc3.cpp`).
- C_D is the smallest space that contains the axioms and is closed under multiplying its elements of degree ≤ D − 1 by a variable. D is the least degree with 1 ∈ C_D.
- Multiplication is in the ring: x_e·M = M if e ∈ M, 0 if e meets a lesson of M, M ∪ {e} otherwise.
- Echelon form in a graded-lex order over F2 or F3, incremental in D, with lead-only reduction. At the last degree, once few non-pivot faces remain, a dense quotient mode keeps the normal form of every face and tests membership exactly.
- In sparse mode a random filter (64 annihilators over F2, 40 over F3) skips products that look redundant. It can only delay a refutation, never create one: every reported refutation is an exact derivation of 1.

**Face profile, ν and K\*.**
- `indpoly.cpp`: the exact profile p_0 … p_ν (independence polynomial of the conflict graph, by branching, splitting into components and memoising), ν, and the mode K*.
- `prefmc.cpp`, where `indpoly` is too slow (m ≈ 96): the exact prefix p_0 … p_4 and an MCMC estimate of the mean face size. It matches the exact mean to 0.002 on two instances where both run, and K* is within ±1 of the mean on every instance with an exact profile.

**Hilbert function.** H(k) = dim V_k / (C_{D−1} ∩ V_k), read off the pivot counts per degree of the last closure that does not refute.

## Result

| m (mean) | instances | D over F2 | D over F3 | K* | D/K* |
|---|---|---|---|---|---|
| 31.5 | 12 | 2 on 8, 3 on 4 | 2 on 6, 3 on 6 | 5.75 (exact) | 0.41–0.43 (max 0.50) |
| 50.0 | 9 | 3 on 9 | 3 on 7, ≥ 3 on 2 (time cap) | 9.22 (exact) | 0.33 |
| 57.0 | 3 | 3 on 3 | 3 on 2, ≥ 3 on 1 (time cap) | 10.0 (exact) | 0.30 |
| 96.0 | 10 | ≥ 3 on 10 | ≥ 3 on 10 | ≈ 17.4 (MCMC, 16.0–18.8) | ≥ 0.17, open |

- **K\* grows linearly:** K* ≈ 0.18·m ≈ 0.6·ν.
- **D does not:** it moves from 2 to 3 between m ≈ 31 and m ≈ 50 and stays at 3 up to m = 57. In no finished instance with m ≥ 48 do F2 and F3 differ.
- **D/K\* ≤ 0.5 on every finished instance**, and its mean falls from 0.42 to 0.30.
- **m ≈ 96 is open.** Degree 2 fails exactly on all 10 instances over both fields, so D ≥ 3. The degree-3 closure has about 0.5 million faces; one F2 run (m = 90, 489,503 faces of size ≤ 3) ran 90 minutes in dense mode without deciding. Reaching D ≥ K* there would need D ≥ 17; merely keeping the m = 57 ratio would need D ≈ 5. Nothing in the data points that way, but D at m ≈ 96 is not measured beyond the lower bound 3.

Per-instance values (m, E, ν, K*, D over both fields, H(k), steepness) are in `tables.md`; the m ≈ 96 lower bounds and MCMC estimates in `results/m90_d2_lowerbound.txt`.

## Why: the conflict zeros are derivable at degree 2

Compare the history ring with the plain Boolean cube encoding of the same formula, where each conflict is a degree-2 axiom x_a·x_b = 0 (`gen.py cube`, `ringcube.sh`, `results/ring_vs_cube.txt`):

| instance | D, ring | D, cube | H(0..2), ring | H(0..2), cube | monomials of degree ≤ 2, ring / cube |
|---|---|---|---|---|---|
| m30_3 | 3 | 3 | 1, 28, 110 | 1, 28, 110 | 1,557 / 2,017 |
| m30_7 | 3 | 3 | 1, 35, 225 | 1, 35, 225 | 1,878 / 2,486 |
| m30_11 | 3 | 3 | 1, 26, 38 | 1, 26, 38 | 1,508 / 2,017 |
| m48_1 | 3 | 3 | 1, 24, 35 | 1, 24, 35 | 4,499 / 5,357 |
| m48_7 | 3 | 3 | 1, 26, 82 | 1, 26, 82 | 2,978 / 3,571 |

The cube has more monomials (the difference is exactly the number of conflict pairs: 460, 608, 509, 858, 593), yet the quotient has the same dimension at every degree ≤ D − 1, and D is the same.

This is exact, not approximate. Setting the conflict monomials to zero is a projection π from the cube onto the ring that commutes with multiplication by a variable, so it maps the cube's closure onto the ring's closure at each degree and induces a surjection of the quotients. Equal dimensions make it an isomorphism. Hence every conflict product x_a·x_b already lies in the cube's degree-2 closure. The starting point is visible by hand: x_a times the point axiom of a shared port v gives Σ_{e∋v, e≠a} x_a·x_e = 0 at degree 2; the dimension count shows that the closure goes on to contain each product on its own.

So the history ring only removes monomials the cube's closure has already made zero. It changes the ambient count N(k), not the derivable space. Encoding first-writer-wins as ring zeros cannot raise D, and the measured D is the cube's.

**Steepness.** The same holds for the shape of H. At K = D − 1 = 2, the drop ρ = (H(K) − H(K−1))/H(K) is 0.68–0.95 on most forgeries, as steep as random 3-CNF in the cube (0.92, n = 40, 240 clauses) and PHP (0.60–0.79). Two instances plateau at ρ ≈ 0.31 (H = [1, 26, 38] and [1, 24, 35]), the usual small-instance collapse just before refutation. The ambient gain is 0.96–0.98 in both the ring and the cube, because K = 2 is far below the mode in both.

## Sanity checks

| check | result | file |
|---|---|---|
| C++ engine against an independent pure-Python implementation (`ref_srpc.py`) | same D over F2 and F3 on every pair run (forgeries, m = 24–30) | `xcheck.py` |
| sparse Count3 (random triples on m points, m ≢ 0 mod 3, every point required), m = 31, 47, 61, 91 and two denser instances | D = 1 over F3 on all 14 (Σ_v of the axioms is −m ≠ 0 mod 3); D = 1–3 over F2 | `results/sanity.jsonl` |
| functional PHP, n + 1 pigeons into n holes, n = 3–7 | D = 3, 3, 4, 4, 5, i.e. ⌈n/2⌉ + 1, the known profile; exact K* = 2, 3, 4, 5, 5; ν = n | `results/sanity.jsonl` |
| honest keys (satisfiable), m = 18–24 | never refuted up to D = 5 over F2 and F3; H(k) plateaus at the number of solutions | `results/controls.jsonl` |
| Goldreich one-hot encoding with y in the image (satisfiable), n = 8 | not refuted at D = 2 over F2 or F3; H(2) = 1, a unique solution | `results/controls.jsonl` |
| `srpc` against `srpc3`, sparse against dense mode | identical D and identical pivot counts per degree on PHP n = 4–7 and forgeries | |
| ring against cube encoding | same D and same H(k) for k ≤ D − 1 on 5 instances (above) | `results/ring_vs_cube.txt` |

The pipeline refutes Count3 at degree 1 at p = 3, reproduces the PHP degree profile, and never refutes a satisfiable instance.

## The Goldreich one-hot encoding: degenerate at feasible n

`gen.py gold n mo seed` writes a Goldreich xorAnd formula (P = x₁⊕x₂⊕x₃⊕x₄x₅, mo = 1.5·n outputs, random 5-sets, y drawn outside the image by enumerating all 2^n inputs) as an exact cover:
- points: input cells i, outputs j, and (i, j, b) for i ∈ S_j;
- writer x_{i,b} covers cell i and every (i, j, 1−b);
- minterm z_{j,a}, for each a with P(a) = y_j, covers output j and every (S_j[k], j, a_k).

An exact cover exists iff y is in the image.

| n | mo | variables | instances | D over F2 | D over F3 | K* (exact) | ν | D/K* |
|---|---|---|---|---|---|---|---|---|
| 8 | 12 | 208 | 3 | 2 | 2 | 12 | 19 | 0.17 |
| 10 | 14–15 | 244–260 | 3 | 2 | 2 | 14–15 | 23–24 | 0.13–0.14 |
| 12 | 16–18 | 280–312 | 3 | 2 | 2 | 16–18 | 27–29 | 0.11–0.13 |
| 14 | 21 | 364 | 1 | 2 | 2 | 20 | 34 | 0.10 |

- D = 2 everywhere, D/K* = 0.10–0.17 and falling (`results/gold.jsonl`).
- This is degenerate at these sizes. One minterm fixes 5 inputs, so a degree-d line in the ring is a cube line of degree ≤ 5d, and two minterms already see 10 of n ≤ 14 inputs.
- A linear lower bound on the cube degree would translate only into D ≥ Ω(n)/5 in the ring, which needs n ≫ 50 to show. At n = 16 degree 3 already has about 10⁷ faces. The data say nothing about large n beyond the absence of any rise at small n.

## Limits

- **m ≈ 96:** only D ≥ 3 is exact (10 of 10, both fields).
- **m ≈ 57:** 3 instances, not 10, for lack of wall-clock time. At m ≈ 50, two F3 runs hit the 1,200 s cap at degree 3.
- **K\* at m ≈ 96** is from MCMC (mean ± 0.01, mode within ± 1).
- **Steepness** is measured over at most three degrees (K = D − 1 ≤ 2).
- **Goldreich** is degenerate at n ≤ 14.
- The degree-2 derivability of the conflict zeros is checked exactly on 5 instances, not proved for all.

## Files and commands

| File | Content |
|---|---|
| `srpc3.cpp` | exact PC closure in the history ring, F2/F3, sparse and dense-quotient modes: `srpc3 p Dmax [maxfaces] [maxsec]` |
| `srpc.cpp` | the first, simpler engine, used for cross-checks |
| `indpoly.cpp` | exact face profile, ν, K* |
| `prefmc.cpp` | exact face prefix and MCMC mean face size |
| `gen.py` | instance families: `forge`, `honest`, `count3`, `php`, `gold`, `cnf`, `cube` |
| `ec.py` | the natural-key model and its cheap certificates (mod-q, lattice, LP) |
| `ref_srpc.py` | pure-Python reference closure, for `xcheck.py` |
| `run1.py` | runs one instance through `srpc3` and `indpoly`/`prefmc`, prints one JSON line |
| `batch.sh`, `sanity.sh`, `goldbatch.sh`, `ringcube.sh` | drivers |
| `tables.py`, `analyze.py` | tables from `results/*.jsonl` (`tables.md`) |
| `core.py` | point-core upper bounds on D (not used in the tables) |
| `results/` | `m30`, `m48`, `m60`, `gold`, `sanity`, `controls` (JSON lines), `m90_d2_lowerbound.txt`, `ring_vs_cube.txt` |

Instance files are not stored. Every family in `gen.py` is deterministic in its arguments (a seeded `random.Random`), so `gen.py` regenerates them bit for bit into `inst/`; the scripts below do this when a file is missing. The input format of the engines is `nv nconf nax`, then the conflict pairs, then one axiom per line as `nterms {coef k v1 … vk}`.

Python 3 with numpy and scipy (for `ec.py`), and g++. Run from this folder:

```sh
g++ -O2 -march=native -o srpc3 srpc3.cpp
g++ -O2 -march=native -o srpc srpc.cpp
g++ -O2 -march=native -o indpoly indpoly.cpp
g++ -O2 -march=native -o prefmc prefmc.cpp

./sanity.sh quick                     # a few seconds: Count3, PHP n <= 5, one honest key
./sanity.sh                           # full controls -> results/sanity.jsonl
./batch.sh m30 40 13 1 12 5 900       # tag n t seed_from seed_to Dmax sec/field -> results/m30.jsonl
./batch.sh m48 62 21 1 12 4 1200
./batch.sh m60 75 25 1 10 4 1200      # stopped after 3 instances
for s in $(seq 1 10); do python3 gen.py forge 120 3 40 $s inst/m90_$s.txt
  ./srpc3 2 2 < inst/m90_$s.txt; ./srpc3 3 2 < inst/m90_$s.txt; ./prefmc 4 20000 8 < inst/m90_$s.txt; done
./goldbatch.sh                        # -> results/gold.jsonl (stopped at n = 14)
./ringcube.sh                         # -> results/ring_vs_cube.txt
python3 gen.py honest 30 4 0 inst/honest_0.txt                  # honest keys: draws 0, 1, 2 of seed 4
GOLD_SAT=1 python3 gen.py gold 8 12 1 inst/goldsat_8_1.txt      # Goldreich control with y in the image
python3 gen.py cnf 40 240 1 inst/cnf_40_240.txt; ./srpc3 2 5 < inst/cnf_40_240.txt   # cube steepness reference
python3 xcheck.py                     # C++ against Python (slow)
python3 tables.py > tables.md
```

Environment knobs of `srpc3`: `QMAX`, `SATR` and `MEMMAX` (switch to dense mode), `FTRIG` (filter refresh), `PROG` (progress). The undecided m = 90 run was `SATR=0.17 QMAX=100000 MEMMAX=5500000000 PROG=1 ./srpc3 2 3 80000000 5400 < inst/m90_1.txt`.
