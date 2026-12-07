# Degree-3 algebraic attack on the Goldreich learner: a small-size effect

## Question

Does Polynomial Calculus over GF(2) refute or invert the Goldreich learner's constraints in bounded degree? The constraints are P(x_S) = y_j with P = x₀ + x₁ + x₂ + x₃x₄ (xorAnd), m = Δn uniformly random injective 5-tuples, and S and y public. By `key_iff_sat` (`lean/HardHalf.lean`), forging a lived history is exactly satisfying this system.

## Method

- `pc.cpp` computes the degree-d PC closure with Boolean axioms, over GF(2) or GF(p), for n ≤ 62 (64-bit monomial masks). There are two linear-algebra backends, M4RI and FLINT, and they agree.
- `pc128.cpp` is the same closure with 128-bit masks. It matches `pc` exactly for n = 20–40.
- `driver.py` generates instances and finds the minimal refutation degree. `planted.py` and `fixed_d.py` run planted recovery and fixed-degree checks, and `analyze.py` builds the tables.
- `dscan.py` (with `mydrv.py`) scans the density Δ at fixed n.

Build with `g++ -O2 -o pc pc.cpp` (link M4RI/FLINT as in the header of `pc.cpp`), and the same for `pc128`.

## Results

**At fixed Δ ∈ {1.5, 2, 3} and n ≤ 62, degree 3 suffices.** It refutes unsatisfiable instances and recovers the planted secret completely (codimension 1) in 3–4 rounds (`results.jsonl`, `planted.jsonl`). Over GF(3) the degree is 5–6 for n ≤ 16, too small a range to conclude.

**The relevant variable is the density, not n alone.** Degree 3 succeeds only above a threshold Δ*₃(n), and that threshold rises with n. The transition is all-or-nothing: an instance is either solved completely or gets at most a few linear facts.

| n | 30 | 40 | 50 | 56 (unsat) | 62 | 70 | 80 |
|---|---|---|---|---|---|---|---|
| Δ*₃(n) | ≈ 0.9 | ≈ 1.0 | ≈ 1.2 | ≈ 1.2 | ≈ 1.3 | > 1.3, ≤ 1.5 | > 1.5 |

- **At Δ = 1.5:** n = 70 is still solved. At n = 80 it fails on all three planted instances run, with independent seeds: 0, 2 and 3 linear facts out of 80 (codimensions 11,527, 6,070 and 7,509 of 85,401; the last is `big80.log`).
- **At m = n (Δ = 1):** degree 3 fails from n ≈ 50.
- **The fit:** over this range Δ*₃(n) grows roughly like n^0.6–0.7. A lower bound on the threshold of order (ln n)/5 is immediate: once n ≳ e^{5Δ}, some variables appear in no constraint and cannot be recovered.

**Why small instances are easy.** At these sizes the instances are dense. At n = 62, 98.5 % of the constraints share at least two variables with another constraint, against 2.8 % at n = 10⁴. The closure works by collective Gaussian elimination, and each derived linear fact feeds the next round (`big15.log`: first-stage rank 7,449 of 57,226, then codimension 1). Degree 2 alone derives no linear fact on an n = 50 instance that degree 3 solves.

## Conclusion

- The bounded-degree success is a small-size effect. For any fixed Δ, degree 3 fails once n is large enough. This is consistent with the known regime of algebraic attacks on local generators with this predicate (Applebaum–Lovett), which needs m much larger than n.
- No theorem is affected. The resolution size bound `hardness_exp_linear` concerns a different proof system, and the conditional example (xorAnd, random wiring, m = n) stands.
- **Concrete parameters.** Instances with n below about 45–50·Δ are inverted by degree-3 elimination. Concrete parameters must be well above that, in line with the concrete-security sizes in the literature (several hundred variables or more).
