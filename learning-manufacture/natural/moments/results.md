# Plurality threshold of the natural key: first and second moment

Folder: `m2moment/` (scratch, in-house). Scripts: `fm.py` (first-moment exponents), `sm.py` (annealed second moment),
`smdeg.py` (degree-conditioned second moment), `fin.py`/`fin2.py`/`agg.py` (exact finite-N first moments on the
re-generated plurality instances), `nat.py` (natural generator, identical to `plural.make` + greedy; checked: all 290
regenerated instances reproduce the recorded |W|), `nulls.py`/`aggn.py`/`chk.py` (natural vs planted nulls on the same
W, DLX counts), `scan.py` (thresholds and finite-n table). Raw data: `fin_res.jsonl`, `nulls.jsonl`.

## 0. Summary

| quantity | value | status |
|---|---|---|
| first-moment threshold, planted G(N,M) model, decoy density δ = decoys inside W per port of W | δ₁ = 2.1915 | rigorous (Markov) |
| same, conditioned on the decoy degree sequence (configuration model) | δ₁ᵈᵉᵍ = 2.2195 | rigorous modulo standard config→simple transfer |
| in natural units (δ_nat(c) measured at n = 6000) | **c₁ ≈ 3.65 (3.69 degree-conditioned)** | first moment on the natural δ(c) |
| same with W treated as uniform (no greedy bias) | c ≈ 3.74 (3.78) | — |
| old estimate c* ≈ 3.55 (RESULTS S2) | = G(N,p) version (2.059) + uniform-W map (c = 3.57) | superseded |
| plurality side c₂ | conjecturally c₂ = c₁ (δ₂ = δ₁ᵈᵉᵍ). Proved only: P(Z≥1) ≥ e^{−εN}, ε = 0.0024 (c = 4) … 0.0011 (c = 5) | second moment fails by a small exponent even after degree conditioning |
| nearest other cover (planted model) | no cover at distance < x_lo·|P|: x_lo = 0.54 / 0.42 / 0.35 at c = 4 / 4.5 / 5 | rigorous (Markov, planted model) |
| typical other cover | at distance x*·|P|, x* = 0.81 / 0.85 / 0.87 (overlap 0.19 / 0.15 / 0.13) | first moment; matches data |
| entropy of covers per port of W | φ* = +0.032 / +0.075 / +0.115 at c = 4 / 4.5 / 5; −0.066 at c = 3 | first moment = SP complexity Σ within error |

Greedy bias enters mainly through the decoy density: real keys have 2–4 % more decoys inside W than a uniform W
would (δ_nat/δ_unif = 1.043 at c = 3, 1.027 at c = 4, 1.021 at c = 5), which moves the threshold down by ≈ 0.1 in c.
At fixed (|W|, #decoys) the cover counts of real keys are statistically indistinguishable from planted nulls (uniform
decoys, degree-preserving shuffles, re-drawn P), see §4.

## 1. Model and definitions

Natural key: n ports, k = c·n uniform 3-subsets (duplicates merged), random order, greedy maximal packing P, W = ∪P.
Every exact cover of W by curriculum triples is greedy-reachable (proved in `natural/plurality/`), so the secrets of a
key are exactly the exact covers of W in H_W = {curriculum triples ⊂ W}. Let

* N = |W|, m = N/3 = |P|, decoys D = H_W \ P, M = |D|, **δ = M/N** (decoys inside W per port of W);
* Z = number of exact covers of W by H_W other than P;
* for a cover C, **x = |P \ C|/m** (distance from P; 1 − x is the overlap), r = xm = number of decoys C uses.

**Planted model PL(N, M):** P is a fixed partition of W into m triples; D is a uniform M-subset of the
T′ = C(N,3) − m other triples (G(N,M)-type). **Configuration model CF(N, d):** decoy degree sequence d = (d_v) fixed,
Σd_v = 3M, decoys = uniform matching of the 3M half-edges into triples. Matched densities (natural ensemble):

| c | 3.0 | 3.25 | 3.5 | 3.75 | 4.0 | 4.5 | 5.0 |
|---|---|---|---|---|---|---|---|
| \|W\|/n (n = 6000) | 0.7705 | 0.7812 | 0.7892 | 0.7914 | 0.7982 | 0.8094 | 0.8175 |
| S1 formula 1 − (1+6c)^(−1/2) | 0.7706 | 0.7791 | 0.7868 | 0.7937 | 0.8000 | 0.8110 | 0.8204 |
| δ_nat (n = 6000, 6 inst.) | 1.699 | 1.892 | 2.091 | 2.264 | 2.454 | 2.847 | 3.249 |
| δ if W were uniform: (c − ω/3)ω² | 1.629 | 1.815 | 2.004 | 2.196 | 2.389 | 2.782 | 3.181 |

## 2. First moment

### 2.1 Exact formula (planted model)

A cover at distance r keeps m − r triples of P and partitions the remaining 3r ports into r decoys, none of which is a
P-triple. Hence, exactly,

  E[Z] = Σ_{r=2}^{m} C(m, r) · D_r · (M)_r / (T′)_r,  D_r = Σ_i (−1)^i C(r,i) · (3(r−i))! / ((r−i)! 6^(r−i)),

where D_r counts partitions of 3r points into triples avoiding r fixed triples ((a)_r is the falling factorial).
Validation: on 25–40 planted instances per cell with the same (N, M) as real keys, the sample mean of Z (DLX) agrees
with this formula (e.g. 145 vs 115, 156 vs 187, 1140 vs 1030; table in §5.2).

### 2.2 Annealed entropy as a function of the distance

With r = xN/3 and Stirling (uniform in r ≤ m), (1/N) ln E[Z_x] → φ(x; δ):

  **φ(x; δ) = H(x)/3 + (x/3)·ln(3δx²/e²) + δ·g(x/(3δ)),  g(y) = −(1−y)ln(1−y) − y,**

H the binary entropy. Terms: choice of the r dropped P-triples; number of triple-partitions of the 3r freed ports
times the probability (M/T)^r that all r are decoys; the hypergeometric correction for a fixed M (the G(N,p) version
drops it and has its x = 1 zero at the classical e²/3 = 2.46). Properties:

* small x: φ ≈ (x/3)(ln(3δx) − 1) < 0. Covers at bounded distance have E = O(N^(−r)) (r = 2 term: 18δ²/N²); local
  swaps vanish, as observed (≤ 3-swaps: 0 at n ≥ 120);
* stationarity: **3δ·x(1−x)(1 − x/(3δ)) = 1** gives the typical distance x*;
* φ has a lower zero x_lo when φ* > 0: the exponentially many covers are all at distance ≥ x_lo·m.

| c | δ_nat | φ* = max_x φ | x* | overlap 1−x* | x_lo | φ*ᵈᵉᵍ (§2.3) | SP complexity Σ per port of W (lsa-stress, measured) |
|---|---|---|---|---|---|---|---|
| 3.0 | 1.699 | −0.066 | 0.66 | — | — | −0.070 | −0.04 … −0.09 |
| 3.25 | 1.892 | −0.039 | 0.72 | — | — | −0.043 | |
| 3.5 | 2.091 | −0.013 | 0.76 | — | — | −0.017 | |
| 3.75 | 2.264 | +0.009 | 0.79 | 0.21 | 0.65 | +0.006 | |
| 4.0 | 2.454 | +0.032 | 0.81 | 0.19 | 0.54 | +0.029 | +0.03 … +0.05 |
| 4.5 | 2.847 | +0.075 | 0.85 | 0.15 | 0.42 | +0.073 | +0.05 … +0.08 |
| 5.0 | 3.249 | +0.115 | 0.87 | 0.13 | 0.35 | +0.113 | +0.10 … +0.13 |

(φ* for c ≤ 3.5 is the max over x ∈ [0.3, 1], the "far" exponent.) The annealed cover entropy agrees with the SP
complexity measured at n up to 1500 at every density: with W0 = 0 (isolated frozen solutions) each SP cluster is one
cover, so Σ is the quenched cover entropy, and **quenched = annealed** to within the SP error bars. That is the
replica-symmetric/no-condensation situation in which a second moment argument can succeed.

**Threshold.** max_{x∈(0,1]} φ(x; δ) < 0 iff δ < **δ₁ = 2.1915** (G(N,p) version: 2.0589).

### 2.3 Degree-conditioned first moment (configuration model)

Conditioning on the decoy degree sequence d, with w_t = Π_{v∈t} d_v for each P-triple t,

  E[Z | d] = Σ_r e_r(w) · (3r)!/r! · (M)_r · (3M−3r)!/(3M)!  · (1 + o(1)),

e_r the elementary symmetric polynomial of the weights. P-triples with a degree-0 port have w_t = 0 and are forced,
which removes the annealed overcount from rare degree profiles. Per port, with d iid Poisson(3δ),
(1/m) ln e_{xm}(w) → inf_θ { E ln(1 + θw) − x ln θ }. Threshold: **δ₁ᵈᵉᵍ = 2.2195** (> δ₁, as it must be: Jensen).

### 2.4 What is rigorous (first moment)

**Theorem 1 (uniqueness below δ₁; planted model).** Fix δ < δ₁ = 2.1915. In PL(N, δN), P(Z ≥ 1) ≤ E[Z] = O(N⁻²).
Proof: Markov plus the exact formula of §2.1; Stirling bounds with explicit constants give
E[Z_r] ≤ poly(N)·e^{Nφ(r/m)} uniformly, φ < 0 on (0,1] for δ < δ₁, and for r ≤ εN the terms are bounded by
(C r/N)^r. ∎ The same argument in CF(N, d) for degree sequences with empirical law close to Poisson(3δ) gives
uniqueness for δ < δ₁ᵈᵉᵍ = 2.2195. Transferring it to the uniform simple hypergraph with given degrees uses
P(simple) = Ω(1) for max degree O(log N/log log N) (standard).

**Theorem 2 (isolation; planted model, any δ).** For every x < x_lo(δ), whp no cover other than P lies within distance
x·m of P. With x_lo = 0.54 / 0.42 / 0.35 at c = 4 / 4.5 / 5, every other secret differs from the lived one in at least
about 54 / 42 / 35 % of its triples. Same proof, restricted to r < x·m.

## 3. Second moment

### 3.1 Annealed second moment (planted G(N,M))

Ordered pairs (C1, C2) are classified by the fraction of P-triples kept by both (α_A), by C1 only (α₁), by C2 only (α₂)
or by neither (α_R, region R), and by the number sN of decoys they share (shared decoys lie in R). C1's other decoys
partition B₂ ∪ R∖S, C2's partition B₁ ∪ R∖S, and K = s + k₁ + k₂ distinct decoys must be present, k₁ = α₂/3 + α_R/3 − s,
k₂ = α₁/3 + α_R/3 − s:

  Ψ = H(α)/3 + α_R·H(3s/α_R) + Σ_{κ∈{s,k₁,k₂}} κ·ln(27δκ²/e²) + δ·g(K/δ).

On the diagonal (C1 = C2) Ψ reduces to φ (checked). Numerical maximisation (`sm.py`, 40 random starts):

| δ | 2φ* | Ψ at the "independent" overlap α = ((1−x*)², x*(1−x*), x*(1−x*), x*²), s optimised | max Ψ | argmax (α_A, α₁, α₂, α_R; s) | excess max Ψ − 2φ* |
|---|---|---|---|---|---|
| 2.20 | 0.00213 | 0.00724 | 0.00991 | 0.065, 0.142, 0.142, 0.650; 0.047 | 0.0078 |
| 2.47 | 0.0675 | 0.0725 | 0.0741 | 0.046, 0.131, 0.131, 0.692; 0.044 | 0.0066 |
| 2.82 | 0.1449 | 0.1494 | 0.1503 | 0.032, 0.117, 0.117, 0.733; 0.039 | 0.0054 |
| 3.27 | 0.2339 | 0.2377 | 0.2382 | 0.021, 0.103, 0.103, 0.772; 0.034 | 0.0043 |
| 4.00 | 0.3582 | 0.3610 | 0.3612 | 0.012, 0.085, 0.085, 0.817; 0.029 | 0.0030 |

**Proposition 3 (annealed second moment fails, mildly).** In PL(N, δN), E[Z²]/E[Z]² = e^{Θ(N)} for δ ∈ [2.2, 4]: the
exponent excess is 0.003–0.008 per port of W. Paley–Zygmund then gives only P(Z ≥ 1) ≥ e^{−0.0066N} at c = 4.
(Numerical maximisation of an explicit function, not interval-certified.)

**Diagnosis: mostly degree fluctuations (60–75 % of the excess, §3.2), not clustering or condensation.** The maximiser sits at a positively correlated
point: both covers keep the same P-triples more often than independence predicts (α_A = 0.046 against
(1 − x*)² = 0.035). This is the signature of P-triples with low decoy degree being kept by every cover. With only
(N, M) fixed, the empirical decoy-degree law fluctuates by O(N^(−1/2)), so ln E[Z | d] fluctuates by Θ(√N), and
E_d[E[Z|d]²]/E[Z]² = e^{σ²N}. An excess of 0.0066 per port gives sd(ln Z) ≈ (0.0066N)^(1/2) ≈ 0.7 at N = 72. The
measured spread is sd ln(Z/E[Z]) = 0.5–1.0 on planted instances at N = 45–75 (§5.2), consistent with this. This is the
classical situation for perfect matchings in sparse random (hyper)graphs. The standard fix is to condition on degrees;
§3.2 shows that it removes most but not all of the excess.

### 3.2 Degree-conditioned second moment (configuration model)

In CF(N, d) the pair weight per P-triple t is 1 (type A), w_t (types B₁, B₂), or Π_{v∈t}(u·d_v + d_v(d_v−1)) (type R,
where u marks a port covered by a shared decoy, using one half-edge for both covers, and d_v(d_v−1) is two different
half-edges). The configuration factor for K distinct decoys is (M)_K·6^K·(3M−3K)!/(3M)!. The exponent
Ψᵈᵉᵍ(α₁, α₂, α_R, ρ) (ρ = shared-decoy ports per P-triple) is a Legendre transform over 4 multipliers plus the explicit
configuration terms (`smdeg.py`).

Numerical maximisation (`smdeg2.py`, log-space inner transform). It is restricted to the symmetric slice α₁ = α₂;
the annealed optimum is symmetric, but asymmetric directions were not checked. The diagonal check passes
(C1 = C2 reproduces φᵈᵉᵍ to 10⁻⁵):

| δ (≈ c) | 2φ*ᵈᵉᵍ | x* | Ψᵈᵉᵍ at the independent overlap (shared decoys optimised) | max Ψᵈᵉᵍ | argmax (α₁ = α₂, α_R, ρ) against independent (x*(1−x*), x*²) | **excess** | annealed excess (§3.1) |
|---|---|---|---|---|---|---|---|
| 2.25 (3.7) | 0.00770 | 0.775 | 0.00707 | 0.01072 | 0.143, 0.639, 0.447 vs 0.174, 0.601 | **+0.0030** | 0.0078 (δ = 2.2) |
| 2.47 (4.0) | 0.06130 | 0.805 | 0.06128 | 0.06368 | 0.134, 0.676, 0.415 vs 0.157, 0.648 | **+0.0024** | 0.0066 |
| 2.82 (4.5) | 0.13979 | 0.839 | 0.14018 | 0.14146 | 0.121, 0.721, 0.371 vs 0.135, 0.703 | **+0.0017** | 0.0054 |
| 3.27 (5.0) | 0.22986 | 0.868 | 0.23035 | 0.23096 | 0.106, 0.763, 0.323 vs 0.115, 0.753 | **+0.0011** | 0.0043 |

Numerical accuracy: the independent-point value deviates from 2φ*ᵈᵉᵍ by up to ±6·10⁻⁴, and Nelder–Mead is capped at
350 iterations. The excess is therefore reliable to about ±6·10⁻⁴: clearly positive for δ ≤ 2.82, marginal at 3.27.

**Proposition 4 (degree-conditioned second moment: fails by a small, decreasing exponent).** Conditioning on degrees
removes 60–75 % of the annealed excess, but not all of it. E[Z²|d]/E[Z|d]² = e^{εN} with ε ≈ 0.0030 / 0.0024 /
0.0017 / 0.0011 at δ = 2.25 / 2.47 / 2.82 / 3.27. The excess decreases with δ and does not reach 0 for δ ≤ 3.3. The
maximiser is again correlated: the two covers keep the same P-triples more often than independent covers would
(α_A = 0.056 against 0.038 at c = 4). So some P-triples have an instance-specific propensity to be kept, beyond what
their degree weight w_t explains: a soft backbone. This matches the stress test: BP marginals predict P-membership
better than degree features (AUC 0.72 against 0.65–0.68 at c = 4). The extra information BP carries is exactly the
heterogeneity that degree conditioning misses.

Consequences:
* Paley–Zygmund gives P(Z ≥ 1 | d) ≥ e^{−εN}·poly: e^{−0.0024N} at c = 4, which is ≈ 0.85 at N = 70 and ≈ 0.6 at
  N = 200. That is useful at experimental sizes but not a w.h.p. statement.
* Under the Gaussian heuristic for ln Z, the excess bounds the quenched-annealed entropy gap by roughly ε/2:
  (1/N)E ln Z ≥ φ*ᵈᵉᵍ − 0.0012 at c = 4. Exponential plurality is therefore robust as soon as φ*ᵈᵉᵍ exceeds about
  0.002, i.e. δ ≳ 2.24 (c ≳ 3.70). This is a heuristic, not a theorem.
* The standard fixes, with their status:
  - (a) **Small-subgraph conditioning** removes only O(1) factors, so it cannot absorb an exponential excess. It
    needs (b) first.
  - (b) **Condition on a richer local profile** of each P-triple, for example its depth-2 neighbourhood type or the
    BP field, in the style of Coja-Oghlan's planted / BP-guided second moments. If the conditioned excess is 0, a
    truncated second moment plus SSC gives Z ≥ 1 whp. Not done here; this is the main technical gap on the
    plurality side.
  - (c) **Count clusters instead of covers.** Pointless here: with W0 = 0, backbone ≈ 0 and no covers within x_lo·m of P
    (Theorem 2; the same isolation around a non-planted cover is plausible but unproved), clusters are single covers.

### 3.3 What is proved, what is not (plurality side)

* **Proved:** Theorems 1–2 (planted / configuration models). Proposition 3 is an explicit computation (numerical
  maximisation, not interval-certified).
* **Computer-assisted, not certified:** the degree-conditioned second-moment exponent (Prop. 4). It shows that the plain degree-conditioned second moment
  does **not** prove plurality (excess 0.001–0.003 > 0).
* **Not proved:** a conditioning (b) under which the excess vanishes. Given one, the remaining steps are standard but
  substantial: (i) an interval-arithmetic certificate that the global maximum sits at the independent point,
  including boundaries and small-K corners; (ii) the Laplace/Gaussian prefactor computation giving E[Z²|d]/E[Z|d]² → const; (iii) small-subgraph conditioning
  (Robinson–Wormald / Janson). Short cycles of the bipartite port–triple graph account for the constant and upgrade
  P(Z > 0) ≥ const to whp and Z ≥ E[Z|d]·e^{−o(N)}. For random d-regular s-uniform hypergraphs this programme was
  carried out by Cooper–Frieze–Molloy–Reed (1996); our setting adds the planted P and a Poisson degree law.
* **Truncation needed:** the count must be restricted to covers with x ∈ [x* − ε, x* + ε] (and P excluded) so the
  diagonal and near-P terms do not interfere. By Theorem 2 nothing lives at x < x_lo anyway.
* **Clustering (Σ > 0 at c ≥ 4)** is not an obstruction here. SP has W0 = 0: each cluster is a single isolated cover
  (backbone ≈ 0, no local swaps, Theorem 2). Hence #clusters = Z and Σ = (1/N) ln Z. The phase is "clustered" only
  in the frozen, isolated-solution sense, as in random XORSAT or perfect matchings, where second moment methods work.
  Condensation (the measure dominated by sub-exponentially many clusters) would show up as Σ_SP < φ_ann. It does not:
  the agreement is within the SP error at c = 4, 4.5, 5.

## 4. Greedy bias

Three mechanisms, quantified:

1. **Density shift (dominant, measured exactly).** Greedy covers high-degree ports, so W collects more triples:
   δ_nat/δ_unif = 1.043 (c = 3), 1.043 (3.5), 1.027 (4), 1.023 (4.5), 1.021 (5). Mapping δ₁ back to c:
   c₁ = 3.645 with the natural δ(c) against 3.744 with a uniform W. **The greedy bias lowers the plurality threshold by
   ≈ 0.10 in c** (δ₁ᵈᵉᵍ: 3.686 against 3.781).
2. **Degree correlations between P and the decoys.** Absorbed exactly by the degree-conditioned first moment E[Z|d,P]
   (weights w_t computed from the real key). On real keys, E_cfg[Z|d] and E_ann[Z] differ by a factor ≈ 2 at N ≈ 70,
   which is the O(1) configuration-model correction (loops, multi-edges), not an exponential effect. Asymptotically
   the shift is φ*ᵈᵉᵍ − φ* ≈ −0.002 to −0.004 per port, i.e. +0.03 in δ, +0.04 in c.
3. **Everything else inside W (beyond N, M, degrees).** Direct test (`nulls.py`). Same W and same M, cover counts
   with DLX (all counts complete):

| n | c | inst | natural: P(Z≥1), median Z, mean ln(1+Z) | degree-preserving shuffle of the decoys | uniform decoys | natural decoys, P re-drawn |
|---|---|---|---|---|---|---|
| 60 | 3.0 | 40 | 0.28, 0, 0.30 | 0.33, 0, 0.32 | 0.30, 0, 0.28 | 0.25, 0, 0.26 |
| 60 | 3.5 | 40 | 0.65, 2, 1.05 | 0.68, 2, 1.12 | 0.65, 2, 1.12 | 0.72, 1, 1.12 |
| 60 | 4.0 | 40 | 0.95, 10, 2.65 | 0.90, 12, 2.71 | 0.93, 22, 2.97 | 0.97, 10, 2.88 |
| 60 | 4.5 | 40 | 1.00, 197, 5.00 | 1.00, 140, 4.98 | 1.00, 148, 5.03 | 0.97, 216, 4.99 |
| 90 | 3.5 | 30 | 0.57, 1, 0.96 | 0.60, 1, 1.17 | 0.70, 2, 1.25 | 0.67, 2, 1.46 |
| 90 | 4.0 | 30 | 1.00, 34, 3.86 | 1.00, 35, 3.77 | 0.97, 32, 3.58 | 1.00, 24, 3.74 |
| 90 | 4.5 | 30 | 1.00, 587, 6.15 | 1.00, 618, 6.25 | 1.00, 873, 6.50 | 1.00, 464, 6.14 |

   No difference beyond sampling noise. The √n-growing planted-vs-null distinguisher of the stress test lives in
   triples *outside* W and in curriculum degrees. Z depends only on (W, H_W), so that signal does not touch the cover
   count. The only effect on Z is through δ (mechanism 1).

Bound used in the threshold statement: |Δc| ≤ 0.15 between planted and natural (0.10 from density, ≤ 0.05 from
degree conditioning, mechanism 3 not resolvable at n ≤ 90).

## 5. Comparison with the measurements

### 5.1 Real keys (plurality seeds, regenerated): exact first moment E_ann(N, M) per instance

| n | c | inst | median N | δ | measured P(Z≥1) | measured median Z (* lower bound) | median E_ann[Z] | median E_cfg[Z\|d] | mean min(1, E_cfg) (upper bound on P(Z≥1) in CF) | pred. mean overlap other/P | meas. mean overlap | pred. nearest dist/\|P\| | meas. min dist/\|P\| (complete counts) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 60 | 3.0 | 20 | 45 | 1.60 | 0.25 | 0 | 0.23 | 0.14 | 0.17 | 0.54 | 0.36 | — | 0.75 |
| 60 | 3.5 | 20 | 48 | 1.98 | 0.65 | 2 | 2.3 | 1.1 | 0.72 | 0.36 | 0.30 | 0.72 | 0.62 |
| 60 | 4.0 | 20 | 48 | 2.35 | 0.80 | 28 | 17 | 12 | 0.93 | 0.25 | 0.20 | 0.56 | 0.47 |
| 60 | 4.5 | 20 | 48 | 2.73 | 1.00 | 64* | 88 | 36 | 1.00 | 0.19 | 0.19 | 0.50 | 0.42 |
| 60 | 5.0 | 20 | 48 | 3.28 | 1.00 | 999* | 1.5e3 | 760 | 1.00 | 0.14 | 0.14 | 0.41 | 0.38 |
| 90 | 3.5 | 10 | 68 | 1.91 | 0.60 | 2 | 0.53 | 0.25 | 0.43 | 0.41 | — | 0.64 | 0.45 |
| 90 | 4.0 | 10 | 72 | 2.46 | 1.00 | 62 | 87 | 27 | 1.00 | 0.22 | — | 0.57 | 0.45 |
| 90 | 4.5 | 10 | 75 | 2.98 | 1.00 | **6934** | **4.1e3** | 2.3e3 | 1.00 | 0.16 | — | 0.44 | 0.40 |
| 120 | 3.0 | 20 | 90 | 1.67 | 0.00 | 0 | 0.022 | 0.016 | 0.03 | — | — | — | — |
| 120 | 3.5 | 20 | 93 | 2.02 | 0.50 | 0 | 1.3 | 0.55 | 0.56 | 0.38 | 0.21 | 0.74 | 0.70 |
| 120 | 4.0 | 20 | 96 | 2.53 | 1.00 | 152* | 177 | 104 | 1.00 | 0.20 | 0.20 | 0.55 | 0.52 |
| 120 | 4.5 | 20 | 99 | 2.90 | 1.00 | 1000* | 1.2e4 | 3.5e3 | 1.00 | 0.17 | 0.17 | 0.45 | 0.42 |
| 120 | 5.0 | 20 | 99 | 3.29 | 1.00 | 1000* | 1.2e6 | 3.8e5 | 1.00 | 0.14 | 0.12 | 0.37 | — |
| 150 | 3.5 | 10 | 117 | 2.07 | 0.30 | 0 | 0.36 | 0.23 | 0.44 | 0.34 | — | 0.70 | 0.56 |
| 150 | 4.0 | 10 | 120 | 2.41 | 0.90 | 106* | 187 | 74 | 0.92 | 0.21 | — | 0.60 | 0.62 |
| 150 | 4.5 | 10 | 120 | 2.78 | 1.00 | 350* | 9.7e3 | 8.0e3 | 1.00 | 0.16 | — | 0.49 | — |
| 180 | 3.5 | 10 | 140 | 2.02 | 0.40 | 0* | 0.47 | 0.36 | 0.41 | 0.38 | — | 0.65 | 0.62 |
| 180 | 4.0 | 10 | 142 | 2.38 | 0.90 | 8* | 204 | 35 | 0.99 | 0.22 | — | 0.60 | 0.65 |
| 180 | 4.5 | 10 | 144 | 2.82 | 1.00 | 35* | 2.1e5 | 5.0e4 | 1.00 | 0.17 | — | 0.46 | — |

(δ here is the per-cell mean of M/N of these particular instances, which varies by ±0.1 between cells. "Predicted
nearest distance" is the smallest r with cumulative E_cfg ≥ 1. Measured overlaps come from `res_*` and are means over
enumerated covers. Starred medians at n ≥ 120 are enumeration caps or timeouts, not counts.)

Reading:
* **Count level:** where counts are complete (n = 60–90), the median Z is within a factor of ≈ 2 of E_ann[Z] at
  c ≥ 4 (n = 90, c = 4.5: 6934 measured against 4100 predicted). The first moment is quantitatively tight, not just an
  upper bound.
* **Uniqueness fractions:** c = 3 mostly unique (bound 0.17–0.03 against measured 0.25–0.00); c = 3.5 about half
  (bound 0.4–0.7 against measured 0.3–0.65); c ≥ 4 essentially always plural.
* **Geometry:** the predicted overlap of the other covers with P (0.20 / 0.17 / 0.14) matches the measured
  (0.20 / 0.17 / 0.12–0.14) at c = 4 / 4.5 / 5. The predicted nearest distance (0.45–0.6 |P|) matches the measured
  0.40–0.62. The asymptotic floor x_lo = 0.54 / 0.42 / 0.35 is a rigorous lower bound for the planted model (Thm 2).
* **c = 3.5 is a finite-size regime.** φ* = −0.013 is so small that E[Z] = O(1) until n ≈ 240. The first moment
  predicts E[Z] = 2.9 / 1.65 / 0.46 / 0.04 / 5·10⁻⁴ at n = 60 / 120 / 240 / 480 / 960 (`scan.py`), so "half unique"
  at n ≤ 180 is expected and turns into "unique whp" for n ≳ 500. Conversely at c = 3.75, E[Z] = 9, 12, 29, 172,
  4.8·10³ (n = 60…960): plural but only weakly at accessible n.

### 5.2 Planted nulls with the real (N, M): first moment is exact, ln Z concentrates

| n | c | inst | mean Z (uniform planted) | mean E_ann(N,M) | median Z | median E_ann | sd of ln(Z/E_ann) (uniform / natural) |
|---|---|---|---|---|---|---|---|
| 60 | 3.5 | 40 | 6.05 | 5.86 | 2 | 2.6 | — |
| 60 | 4.0 | 40 | 145 | 115 | 22 | 20 | 0.90 / 0.88 |
| 60 | 4.5 | 40 | 402 | 497 | 148 | 199 | 0.52 / 0.60 |
| 90 | 3.5 | 30 | 8.6 | 8.2 | 2 | 2.6 | — |
| 90 | 4.0 | 30 | 156 | 187 | 32 | 30 | 0.79 / 0.91 |
| 90 | 4.5 | 30 | 2.7e3 | 2.1e3 | 873 | 1.2e3 | 0.87 / 0.91 |

Mean ln(Z/E_ann) = −0.0 to −0.6 with sd 0.5–1.0, for natural and null keys alike. At these sizes Z ≈ E[Z]·e^{O(1)}.

## 6. Thresholds (final statement)

* **c₁ (uniqueness, rigorous for the planted model at the natural density):** δ < 2.1915 (2.2195 with degree
  conditioning) ⇒ P is the unique cover whp. In natural units c < 3.645 (3.686). Using the measured δ_nat(c) is the
  only non-rigorous step.
* **c₂ (plurality):** **not proved.** What is established: (i) for δ > δ₁ (c > 3.65) the expected number of covers is exponentially
  large; (ii) P(Z ≥ 1) ≥ e^{−εN} with ε = 0.0024 at c = 4 and 0.0011 at c = 5 (degree-conditioned Paley–Zygmund,
  numerically optimised exponent); (iii) the heuristic evidence that the true threshold is c₂ = c₁ ≈ 3.65–3.7: the
  SP complexity equals φ* at c = 3, 4, 4.5, 5; ln Z = ln E[Z] + O(1) (sd 0.5–1.0) on real and planted keys at
  N ≤ 75; and the quenched-annealed gap is at most about 0.0012 per port. Conjecture: δ₂ = δ₁ᵈᵉᵍ = 2.2195
  (c₂ ≈ 3.69, with the greedy density map).
* **Exponential plurality:** above the threshold, ln Z ≈ N·φ* with φ* = 0.032 / 0.075 / 0.115 per port of W at
  c = 4 / 4.5 / 5 (≈ 0.026 / 0.061 / 0.094 per port of the curriculum). Typical covers lie at distance 0.81–0.87·|P|
  from P, and none lies closer than 0.54 / 0.42 / 0.35·|P|.

## 7. The main gap

1. **Natural → planted transfer (contiguity).** All theorems are for PL / CF on W. The natural law of H_W given
   (W, P) is P weighted by #orders producing P. The tests show it matches planted at fixed (N, M) up to n = 90 (§4),
   but no bound on the Radon–Nikodym derivative is proved. The √n-growing distinguisher concerns the outside of W and
   does not enter Z, but this is an argument, not a proof. A proof route: the differential-equation method for greedy
   jointly with the degree profile of H_W, then show that conditionally on that profile H_W is uniform (or
   contiguous to uniform) given (W, P).
2. **The second moment does not close (main gap on the plurality side).** Even conditioned on degrees,
   E[Z²]/E[Z]² = e^{εN} with ε = 0.001–0.003. The cause is a P-triple heterogeneity beyond degrees (a soft backbone,
   visible to BP). Closing it needs a second moment conditioned on richer local profiles (BP fields), then a
   certificate and small-subgraph conditioning. Until then c₂ is a conjecture (= c₁), and the rigorous plurality
   statement is only P(Z ≥ 1) ≥ e^{−εN}.
3. **Finite size.** Between c ≈ 3.4 and 3.8, |φ*| < 0.015 per port, so the asymptotic regime starts only at
   n ≳ 10³. Every measurement in this window (c = 3.5 "half unique") is pre-asymptotic.
