# Kill test: does the noisy-quadratic structure of MAJ5∘XOR_3 break it at linear stretch?

Date 2026-12-07. `lib.py` reimplements the predicate independently of the other scripts.

## Target structure (from `majxor/results.md`)

P(x) = MAJ5(z_1..z_5), z_t = XOR of r=3 inputs, arity 15, 2-resilient. Over GF(2)
MAJ5(z) = 1 + e1(z) + e2(z) **except** on z = 00000 and 11111 (verified: mismatch set is exactly
those two points, agreement 30/32 = 15/16). So each output is a degree-2 equation in x (the block
parities z_t are linear forms), **y_j = 1 + e1 + e2**, true with probability 15/16; correlation 7/8.
The quadratic part e2 = Σ_{s<t} z_s z_t expands to exactly C(5,2)·9 = 90 cross-block products
x_a x_b per output (within-block squares collapse into e1).

## VERDICT

**MAJ5∘XOR_3 is safe from the noisy-quadratic structure at linear stretch, and up to m = o(n^1.5).**
Nothing in this structure gives an attack at m = O(n) or m = n^{1+δ} for δ < 1/2. The 7/8 degree-2
correlation is with a quadratic *form*, not a parity; by 2-resilience it does not localise onto any
low-weight Fourier character, so it buys no shortcut below the generic 2-resilient barrier.

Three independent barriers, all measured below:

| route | cost (samples m) | why |
|---|---|---|
| degree-2 noisy linearisation (LPN-style) | **impossible at any m** | the linearised system is rank-deficient by exactly n (the linear variables are a free n-dim null space); and #monomials ≈ n²/2 ≫ m for m = O(n) anyway |
| exact / Arora–Ge linearisation | **m = Θ(n⁴)** | the true ANF degree is 4; degree-4 XL has Σ_{i≤4}C(n,i) ≈ n⁴/24 unknowns; the "closure" identity (residual)·(blocks-not-all-equal)=0 is degree 7 in z, no shortcut |
| pairwise spectral / correlation (the r=2 attack, generalised) | **fails (overlap at 1/√n floor for all m up to 10n)** | 2-resilience ⇒ every \|S\|≤2 Walsh coefficient is 0 ⇒ no pair signal |
| best known sub-n² route (Kikuchi/AOW–KMOW spectral refutation) | **m ≳ n^{1.5}** | generic 2-resilient bound; the noisy quadratic does **not** beat it |

So r = 3 needs **no modification** for linear (or any m = n^{1+δ}, δ<1/2) stretch. Raising to r = 4
or MAJ7 only buys margin against the n^{1.5} refutation barrier, which the noisy-quadratic structure
does not lower — it is not needed to defeat *this* structure. Keep r = 3.

## Attack 1 — noisy linearisation (`attack1_lin.py`)

**Monomial count.** Distinct degree-2 x-monomials saturate at C(n,2) ≈ n²/2 (90 new pairs per output).
`#unknowns = n + #quads` exceeds m for every Δ ∈ {1.5,2,3,5,10}; it only drops below m near m ≈ n²/2
(e.g. n=40 needs m ≳ 889 ≈ 22n; n=60 needs m ≳ 2000 ≈ 33n). So pure linearisation needs **m = Θ(n²)**.

**Structural rank deficiency (decisive).** The GF(2) coefficient matrix of the degree-2 system has rank
that plateaus at exactly **C(n,2)**, while there are C(n,2)+n unknowns — a null space of dimension **n**
at every m (verified n=20,30,40: rank caps at 190, 435, 780; deficiency = 20, 30, 40 = n). Linearisation
treats x_a x_b as a free variable and forgets x_a·x_b = (x_a)(x_b), so the n linear variables are never
pinned **no matter how large m is**. Degree-2 linearisation therefore *cannot invert at all*, with or
without noise — LPN/BKW/ISD decoding on the linearised system is moot.

**Exact (Arora–Ge).** The honest ANF degree is 4 (verified: ANF degree of MAJ5 over z is 4). Degree-4 XL
has Σ_{i≤4} C(n,i) unknowns: 6 196 (n=20), 102 091 (n=40), 1.67M (n=80), 27M (n=160) → **m = Θ(n⁴)**,
i.e. ≈ 300n at n=20 rising to ≈1.36M·(n/320) — hopelessly super-linear. Raising degree to make the
noisy equation exact lands you here.

## Attack 2 — exploit the 15/16 structure (`attack2_structure.py`)

- **Noisy fraction** (all 5 block parities equal) ≈ 1/16 (empirically 0.03–0.065 at these n). Even
  dropping every noisy output leaves #clean ≈ (15/16)m, still ≪ C(n,2)+n for all Δ ≤ 10 — the n²/2
  monomial barrier and the rank-deficiency of Attack 1 survive subsampling unchanged.
- **Noisy outputs are unobservable.** The y-marginal of the noisy population (y deterministic = z[0])
  and of the clean population are both ≈ 50/50; without x you cannot tell them apart, so there is no
  free subsample of a noiseless quadratic system.
- **Degree-3/4 closure.** The exact identity (MAJ5+1+e1+e2)·(blocks-not-all-equal) = 0 has z-degree up
  to 7 (x-degree up to 21). It is not a low-degree shortcut; the minimal exact relation is the degree-4
  ANF, i.e. Attack 1's degree-4 XL. No gain.

## Attack 3 — correlation / spectral, targeting the 7/8 degree-2 correlation (`attack3_spectral.py`)

Generalises the r=2 pairwise-spectral attack (which inverted r=2 at Δ≥2) to the quadratic form: signed
matrix M[a,b] = Σ_j (−1)^{y_j}·1[(a,b) cross-block pair in scope j], recover from sign of the top
eigenvector.

**Recovery fails at all tested m.** Overlap |⟨sign v_top, σ⟩|/n (planted instances, 3 seeds):

| Δ \ n | 200 | 500 | 1000 | 2000 |
|---|---|---|---|---|
| 1.5 | 0.017 | 0.056 | 0.015 | 0.017 |
| 2 | 0.053 | 0.045 | 0.024 | 0.017 |
| 3 | 0.043 | 0.059 | 0.017 | 0.015 |
| 5 | 0.043 | 0.041 | 0.018 | 0.025 |
| 10 | 0.017 | 0.033 | 0.016 | 0.014 |

Overlap sits at the random-vector floor ≈ 1/√n (0.022 at n=2000) and **decreases** with n — no signal,
at any Δ up to 10. This matches 2-resilience: every degree-≤2 Walsh coefficient is 0, so no pair
correlation exists to be found. (The prior `majxor` run saw the same, 0.0006–0.007 at n=20000.)

**Distinguishing threshold (refutation).** ‖M‖ for planted vs random y, m = 2·n^α (ratio = plant/rand):

| α | n | m | ‖M‖ plant | ‖M‖ rand | ratio |
|---|---|---|---|---|---|
| 1.0 | 200/500/1000/2000 | 400…4000 | — | — | 1.068, 0.975, 0.986, 0.996 |
| 1.25 | 200/500/1000/2000 | 1504…26750 | — | — | 1.005, 0.989, 1.056, 0.999 |
| 1.5 | 200/500/1000/2000 | 5657…178885 | 283→464 | 274→482 | 1.033, 0.953, 1.035, 0.962 |

The naive n×n signed pairwise matrix shows **no planted/random separation (ratio ≈ 1.0) even at
m = n^{1.5}** — it has no spectral signal at all, so this obvious quadratic distinguisher fails
everywhere we can reach. The only known sub-n² lever is the heavier **degree-2 Kikuchi matrix** (an
Θ(n²)-dimensional matrix on pairs of constraints), whose refutation threshold for a 2-wise-uniform
predicate is m ≳ n^{1.5} (Allen–O'Donnell–Witmer; matching KMOW SoS lower bounds). That is a
distinguisher, not an inversion, lives above n^{1+δ} for every δ<1/2, and — the key point for this
kill test — is the *generic* 2-resilient bound: the 7/8 noisy-quadratic correlation does **not** lower
it. The simple-matrix experiment confirms the structure yields nothing easier.

## Files
- `lib.py` predicate, planted instances, quad expansion, GF(2) rank.
- `attack1_lin.py` monomial/rank/degree-4 counts.
- `attack2_structure.py` noise fraction, closure degree, (un)observability.
- `attack3_spectral.py` pairwise-spectral recovery + spectral-norm distinguisher.
