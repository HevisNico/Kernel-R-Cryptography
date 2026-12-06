# B2: hiding of the lived packing — min-entropy, backbone, marginals, parity bias

Folder: `learning-manufacture/lived-commitment/hiding/`.
Milestone: ROADMAP "Second route", B2. Kill criterion: H∞(P | W)/n → 0, or backbone fraction → 1.

## Verdict

1. **The greedy-order posterior is close to uniform over covers. It costs only O(1)–O(εN) bits.**
   - Pr[P′ | W] ∝ Pr_order[greedy outputs P′] is computed **exactly** by a subset recursion (derived below; validated against 10⁸ simulated orders).
   - In all 570 instances, the ratio of the most to the least likely cover is at most e^3.41 ≈ 30.
   - log₂Z − H∞ never exceeds **2.50 bits**. Shannon H is within 0.15 bits of log₂Z on average (max 0.54).
   - The deficit grows roughly linearly but slowly: log₂Z − H∞ ≈ 0.015 bits per port of W at c = 4 (0.40 → 1.42 bits as |W| goes 24 → 96) and ≈ 0.025–0.035 at c = 5–6.
   - This is far below the cover entropy rate, so the greedy weighting does not condense the posterior. Under a REM-style Gaussian heuristic, the per-port log-weight spread is σ ≈ 0.04–0.05 per √port, against a condensation threshold √(2φ) ≈ 0.25–0.32.
2. **c ≥ 4: the kill criterion is not triggered up to n = 120 (full enumeration up to n = 90; mostly full at n = 120 for c = 4).** H∞/|W| (bits per port of W, mean over 20 instances):
   - c = 4: 0.094, 0.078, 0.065, 0.069, 0.065, 0.058 for n = 30…120. log₂Z/|W| = 0.073 at n = 120, still above the first-moment asymptote φ*/ln2 = 0.046.
   - Projected asymptote: about 0.046 − 0.015 ≈ **0.03 bits/port** if the deficit stays linear. That is positive but small, and c = 4 is close to the uniqueness threshold c₁ ≈ 3.65 (≈ 3.55 with greedy bias).
   - c = 4.5: 0.13 → 0.095 at n = 120 (asymptote for log Z: 0.108).
   - c = 5: about 0.15–0.18 at n = 60–90.
   - c = 6: about 0.25 at n = 60–75, and 0.26 at n = 90 once the capped Z is replaced by a Knuth estimate.
   - The decline with n at fixed c is the expected finite-size approach of log Z/N to φ* from above (polynomial prefactors). It is not a drift to 0.
   - In H∞/n units, multiply by |W|/n ≈ 0.80–0.85. For example, c = 4 at n = 120 gives H∞/n = 0.048, and c = 5 at n = 90 gives 0.12.
3. **c = 3.5: killed, as predicted by the moment analysis.**
   - H∞/|W| falls monotonically: 0.063, 0.045, 0.028, 0.024, 0.015, 0.007 for n = 30…120.
   - W has a unique cover in 10/20 instances at n = 120, and the backbone rises to 0.54.
   - This matches Theorem 1 (c < c₁ ≈ 3.65: unique w.h.p.). It is pre-asymptotic only in that the collapse is still in progress.
4. **Backbone does not go to 1 for c ≥ 4.**
   - Mean backbone fraction (lessons of the lived P present in every cover): c = 4 goes 0.17 → 0.004 (n = 30 → 120). For c ≥ 4.5 it is ≤ 0.06 everywhere, and 0 in most cells.
   - The small nonzero values at n = 90 (c = 6) and n = 120 (c ≥ 4.5) come from capped enumeration, where the DFS prefix shares lessons. They are artifacts.
   - Marginals:
     - Almost no lesson of P has greedy marginal > 0.9 (c ≥ 4.5: ≤ 1.5 % of P's lessons).
     - A large share has marginal < 0.1: 17–25 % at c = 4, 25–37 % at c = 4.5, 37–53 % at c = 5, 55–66 % at c = 6.
     - The mean greedy marginal of a lived lesson is 0.23–0.43 (c = 4), 0.17–0.22 (c = 4.5), 0.12–0.16 (c = 5) and 0.09–0.11 (c = 6), consistent with the M2 overlap prediction (19 / 15 / 13 %).
     - The lived P is not singled out. log₂(1/Pr[P_lived | W]) exceeds H∞ by a median of 0.4–2.2 bits (c ≥ 4), i.e. the lived secret is a typical draw, not the posterior mode.
5. **Parity bias is small where entropy is large.** For a public random XOR hash h(P) = ⊕_{j∈P} r_j:
   - c ≥ 5, n ≥ 60: median |Pr[h = 1 | W] − ½| ≈ 0.004–0.009, max ≤ 0.04, and 20/20 instances below 0.05.
   - c = 4: median 0.03–0.07, but a heavy tail. The 90th percentile is 0.12–0.5, driven by instances with Z = 1 or a few covers.
   - c = 3.5: median 0.2–0.5.
   - The greedy bias is close to the uniform-weighting bias, and both scale like 2^(−H₂/2).

**Bottom line.** B2 passes for c ≥ 4.5 with a comfortable margin: H∞ ≈ 0.10–0.26 bits per port of W, essentially all of the cover entropy, no backbone, and negligible parity bias. It passes marginally at c = 4: about 0.06 bits/port measured, about 0.03 projected, and a few-percent chance of a unique cover at n ≤ 90. It fails at c = 3.5, as the first-moment theorem predicts. **The greedy (non-uniform) posterior is not the bottleneck: it costs at most 2.5 bits at these sizes and about 0.015–0.03 bits/port asymptotically.** Hiding is governed by the cover entropy φ*. The open risk is unchanged: plurality itself (c₂ = c₁) is not proved. The second-moment gap is the B5 item, and at n ≥ 120 with c ≥ 5 the measured numbers are lower bounds, because exact enumeration is capped.

## Exact greedy probability of a cover (derivation)

**Characterisation.** Fix the curriculum and an exact cover P′ of W (P′ is a maximal packing; RESULTS M2). A random order makes greedy output P′ iff **every non-P′ lesson e appears after at least one P′ lesson that meets it**.
- (⇐) By induction along the order, everything kept so far lies in P′. A P′ lesson is disjoint from all kept lessons, so it is kept. A non-P′ lesson e has an earlier P′ neighbour, which was kept, so e is rejected.
- (⇒) If the output is P′, a rejected e was blocked by an earlier kept lesson, which lies in P′ and meets e.

**Recursion.** Let N(e) ⊆ P′ be the P′ lessons meeting e. N(e) is nonempty because every lesson meets W. Reveal the P′ lessons in time order. Let T be the set of P′ lessons not yet seen, and call e *alive* while N(e) ⊆ T (no neighbour seen yet). The event fails exactly when some alive e precedes the next P′ lesson. Among the |T| + a(T) relevant items, where a(T) = #{e : N(e) ⊆ T}, the next one must be a specific x ∈ T. Hence

  f(∅) = 1,  f(T) = Σ_{x∈T} f(T∖x) / (|T| + a(T)),  Pr_order[greedy → P′] = f(P′).

This is evaluated exactly by a 2^m subset DP, with a(T) computed by a zeta transform, for m = |P′| ≤ 21 (`weight.c`, mode 0). Equivalently, f = E_t[∏_e (1 − min_{x∈N(e)} t_x)] with t uniform on [0,1]^m.

**Validation (exact formula vs. brute force).** Random orders were simulated in C (`sim.c`), counting the cover output whenever greedy reproduces W. All 66/53/107 covers are cells, with expected counts from f:

| n | c | Z | orders | hits (observed / expected) | χ² / df | p | max \|obs/exp − 1\| | outputs that are not covers |
|---|---|---|---|---|---|---|---|---|
| 18 | 6 | 66 | 10⁸ | 332,054 / 332,182 | 61.0 / 66 | 0.65 | 0.041 | 0 |
| 15 | 6 | 53 | 10⁸ | 927,515 / 929,738 | 56.8 / 53 | 0.34 | 0.019 | 0 |
| 21 | 6 | 107 | 10⁸ | 44,301 / 44,312 | 95.5 / 107 | 0.78 | 0.124 | 0 |

Earlier Python runs with 0.4–4·10⁶ orders on five instances (n = 12–18) had pooled χ² = 310 on 263 df (p ≈ 0.02). The 25–100× larger C runs above show no deviation, so I read that as chance. It is reported for completeness.

**Importance sampling (n ≥ 75, |P′| ≥ 18).** Sequential IS over the reveal order uses the proposal q(x | T) ∝ (|T| − 1 + a(T∖x))^(−γ) with γ = 2. This is unbiased for f, with weight ∏ (|T| + a(T))^(−1)/q. It was tuned against the exact DP on 3 instances (n = 60–75, m = 16–21, 60 covers each):

| γ | samples | bias of ln f | sd of ln f | max error |
|---|---|---|---|---|
| 1 | 200 | −0.01 to −0.03 | 0.10–0.16 | 0.41 |
| **2** | **200** | **−0.01 to −0.03** | **0.095–0.13** | **0.34** |
| 2 | 1000 | ≤ 0.006 | 0.04–0.07 | 0.22 |
| 6 | 1000 | −0.05 | 0.13–0.23 | 1.01 |

Production pipeline:
- Stage 1: all weighted covers with S = 300 (sd ≈ 0.1 nat).
- Stage 2: the 30 heaviest covers are recomputed, exactly if m ≤ 21 (most of n = 75), otherwise by IS with S = 20,000 (sd ≈ 0.015 nat). This prevents the noisy-max inflation of the H∞ estimate.
- For m ≤ 17 (n ≤ 60, apart from 5 instances) every cover is exact.
- Noise of 0.1 nat in the bulk changes H by at most about 0.005 nat. The sum Σf uses IS weights, which are unbiased.

## Protocol

- **Generator.** Identical to `natural/plurality/plural.make`:
  - `rng = random.Random(seed)`, `k = round(c·n)`.
  - L = sorted distinct sampled 3-subsets (duplicates collapse).
  - `order = list(range(len(L))); rng.shuffle(order)`, then greedy maximal packing gives P and W = ∪P.
  - Seed = 1000003·n + 7919·round(10c) + i, i = 0…19 (i = 0…9 at n = 120, c ≥ 4.5).
  - Grid: n ∈ {30, 45, 60, 75, 90, 120} × c ∈ {3.5, 4, 4.5, 5, 6}, 570 instances in all.
- **Enumeration.** `dlx.c` copied unchanged (Knuth DLX, min-size column). It enumerates all exact covers of W by curriculum triples inside W.
  - Caps: n ≤ 75: 10⁶ covers / 60 s. n = 90: 3·10⁵ / 30 s. n = 120: 2·10⁵ / 30 s.
  - "complete" = search tree exhausted. Capped cells: n = 60, c = 6 (1/20); n = 75, c = 5 (1), c = 6 (6); n = 90, c = 4.5 (1), c = 5 (5), c = 6 (17); n = 120, c = 4 (2), c = 4.5 (6/10), c = 5 (10/10), c = 6 (10/10).
  - For capped instances, Z, H∞, H and the backbone refer to the enumerated prefix. These are lower bounds for Z. The backbone is an upper bound. H∞ is approximately a lower bound, because the spread of weights is uniformly small.
  - The lived P is always added if the prefix missed it.
- **Weighting.** Up to N_sub covers per instance are weighted: 10⁴ for n ≤ 75, 3·10³ for n ≥ 90. When Z > N_sub, a uniform random subsample of the enumerated covers is used, always including the lived P.
  - Σf is estimated as (Z/N_sub)·Σ_sub f, and max f by the stage-2-refined maximum over the subsample.
  - H∞ = log₂(Σf / max f). H = log₂Σf − Σ p log₂ f.
  - Uniform weighting: H∞ = H = log₂Z.
- **Backbone.** Computed over all enumerated covers: the fraction of the lived P's lessons present in every cover. Marginals are computed over the weighted subsample.
- **Parity.** 32 independent public hashes h_b(P′) = ⊕_{j∈P′} r_{b,j}, with r ∈ {0,1}^{|L|} drawn from `numpy.default_rng(seed+31337)`. Bias = |Σ p(P′) h_b(P′) − ½| under greedy weights (subsample) and under uniform weights (all enumerated covers). Table 3 reports hash 0 and the mean over the 32 hashes.
- **Knuth estimator (capped cells only).** Random root-to-leaf probes of the same Algorithm-X tree, with estimate = product of branching factors.
  - 20,000 probes for the first two capped instances, 5,000 for the rest.
  - Validated on 40 complete instances with Z ≥ 1000: log₂(Ẑ/Z) has mean −0.08 and sd 0.34 bits.
  - At n = 120 it is unreliable (relative s.e. ≈ 1, several zero estimates) and is shown only for orientation.
- **Hardware.** 3 worker processes. About 80 min wall time for the main grid.

## Caveats (finite size, honesty)

- **Finite-size excess.** log₂Z/|W| at c = 4 (0.073–0.08 at n = 60–120) is still well above the first-moment asymptote 0.046. The measured H∞/|W| therefore overstates the asymptotic value. My projection, about 0.03 bits/port at c = 4, assumes (i) log Z/N → φ*, which is conjectural (c₂ = c₁, B5), and (ii) a linear deficit of about 0.015 bits/port. The deficit per port is flat at c = 4 (0.014–0.017 for n = 30–120) and slowly decreasing at c = 5–6.
- **Unique-cover instances at c = 4.** 2/20, 0, 4/20, 2/20, 1/20 and 0/20 for n = 30…120. On those keys hiding fails completely (H∞ = 0). At c = 4 this is a constant-probability failure at these sizes. It is decreasing but not negligible.
- **Enumeration caps at n = 120, c ≥ 4.5 and at n = 90, c = 6.** The table values come from a DFS prefix (≈ 10⁴–10⁵ covers), which is not a uniform sample of covers. Knuth estimates put log₂Z several bits higher (n = 90, c = 6: about 22.7 vs 16.9 enumerated). So the apparent drop of H∞/|W| at n = 90–120 for c ≥ 5 in Table 4 is a cap artifact. The weight-spread statistics (deficit about 1.8 bits) for those cells cover only the prefix.
- **c = 3.5 is below c₁.** Its decline is the real asymptotic behaviour, not pre-asymptotic noise. "Half unique at n ≤ 180", reported earlier, is consistent: 10/20 unique at n = 120 here.
- **Statistical sizes.** 20 instances per cell (10 at n = 120, c ≥ 4.5). Cell means of H∞/|W| have a standard error of roughly 0.005–0.01.

## Files

- `b2lib.py`: generator, greedy, DLX wrapper, weight wrapper.
- `weight.c`: exact DP and IS for Pr_order[greedy → P′].
- `dlx.c`: copied enumerator.
- `run_b2.py`: per-instance pipeline.
- `analyze.py`: produces `tables.txt`.
- `knuth.py`: Knuth estimator.
- `sim.c`, `validate_c.py` (→ `validate_c.json`), `validate_exact.py`, `validate_big.py`, `validate_cells.py`: formula validation.
- `tune.py`: IS tuning.
- Raw data: `res/r_{n}_{c}.jsonl`, `knuth_capped_*.jsonl`, `knuth_validate.jsonl`.

## Tables
### Table 1: covers and entropies (bits). H_inf, H under greedy-order posterior; log2 Z = uniform-over-covers entropy
| n | c | inst | complete | \|W\| med | \|P\| med | Z med [min,max] | Z=1 | log2Z mean | H∞ mean | H mean | log2Z−H∞ mean [max] | H∞/\|W\| mean (med) | H/\|W\| | log2Z/\|W\| | H∞/n |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 30 | 3.5 | 20 | 20 | 24 | 8 | 4 [1,34] | 5 | 1.69 | 1.50 | 1.68 | 0.19 [0.56] | 0.063 (0.071) | 0.071 | 0.071 | 0.050 |
| 30 | 4.0 | 20 | 20 | 24 | 8 | 8 [1,67] | 2 | 2.64 | 2.24 | 2.61 | 0.40 [0.98] | 0.094 (0.095) | 0.109 | 0.110 | 0.075 |
| 30 | 4.5 | 20 | 20 | 24 | 8 | 14 [2,224] | 0 | 3.73 | 3.16 | 3.68 | 0.57 [1.24] | 0.129 (0.131) | 0.151 | 0.153 | 0.105 |
| 30 | 5.0 | 20 | 20 | 24 | 8 | 122 [2,716] | 0 | 6.45 | 5.54 | 6.39 | 0.90 [1.59] | 0.217 (0.235) | 0.250 | 0.252 | 0.185 |
| 30 | 6.0 | 20 | 20 | 26 | 8 | 430 [33,2913] | 0 | 8.86 | 7.75 | 8.80 | 1.11 [1.67] | 0.301 (0.302) | 0.342 | 0.344 | 0.258 |
| 45 | 3.5 | 20 | 20 | 36 | 12 | 3 [1,76] | 5 | 2.05 | 1.68 | 2.01 | 0.37 [1.26] | 0.045 (0.041) | 0.054 | 0.055 | 0.037 |
| 45 | 4.0 | 20 | 20 | 36 | 12 | 10 [2,90] | 0 | 3.47 | 2.85 | 3.41 | 0.62 [1.09] | 0.078 (0.081) | 0.094 | 0.095 | 0.063 |
| 45 | 4.5 | 20 | 20 | 36 | 12 | 147 [4,6868] | 0 | 6.54 | 5.62 | 6.48 | 0.92 [1.36] | 0.148 (0.157) | 0.171 | 0.173 | 0.125 |
| 45 | 5.0 | 20 | 20 | 36 | 12 | 216 [7,3540] | 0 | 7.87 | 6.69 | 7.80 | 1.18 [1.94] | 0.183 (0.177) | 0.213 | 0.215 | 0.149 |
| 45 | 6.0 | 20 | 20 | 39 | 13 | 5072 [64,99170] | 0 | 11.79 | 10.40 | 11.71 | 1.38 [1.76] | 0.271 (0.277) | 0.306 | 0.308 | 0.231 |
| 60 | 3.5 | 20 | 20 | 48 | 16 | 2 [1,101] | 7 | 1.62 | 1.33 | 1.59 | 0.30 [1.25] | 0.028 (0.022) | 0.033 | 0.034 | 0.022 |
| 60 | 4.0 | 20 | 20 | 48 | 16 | 30 [1,344] | 4 | 3.85 | 3.17 | 3.79 | 0.68 [1.39] | 0.065 (0.076) | 0.077 | 0.079 | 0.053 |
| 60 | 4.5 | 20 | 20 | 48 | 16 | 66 [10,1950] | 0 | 6.35 | 5.36 | 6.27 | 0.99 [1.71] | 0.111 (0.105) | 0.130 | 0.132 | 0.089 |
| 60 | 5.0 | 20 | 20 | 48 | 16 | 1584 [376,91789] | 0 | 10.77 | 9.17 | 10.68 | 1.60 [2.14] | 0.184 (0.184) | 0.215 | 0.217 | 0.153 |
| 60 | 6.0 | 20 | 19 | 48 | 16 | 10584 [1075,1000000] | 0 | 14.26 | 12.65 | 14.18 | 1.61 [2.18] | 0.254 (0.236) | 0.285 | 0.287 | 0.211 |
| 75 | 3.5 | 20 | 20 | 60 | 20 | 2 [1,144] | 7 | 1.87 | 1.49 | 1.84 | 0.38 [1.39] | 0.024 (0.014) | 0.030 | 0.031 | 0.020 |
| 75 | 4.0 | 20 | 20 | 60 | 20 | 65 [1,479] | 2 | 5.03 | 4.20 | 4.96 | 0.83 [1.70] | 0.069 (0.079) | 0.081 | 0.082 | 0.056 |
| 75 | 4.5 | 20 | 20 | 60 | 20 | 392 [4,22103] | 0 | 8.41 | 6.96 | 8.30 | 1.45 [2.09] | 0.113 (0.119) | 0.135 | 0.137 | 0.093 |
| 75 | 5.0 | 20 | 19 | 63 | 21 | 6560 [19,372644] | 0 | 11.61 | 10.09 | 11.52 | 1.53 [2.20] | 0.162 (0.173) | 0.185 | 0.186 | 0.135 |
| 75 | 6.0 | 20 | 14 | 63 | 21 | 184047 [9994,771634] | 0 | 17.39 | 15.52 | 17.28 | 1.87 [2.32] | 0.248 (0.252) | 0.276 | 0.277 | 0.207 |
| 90 | 3.5 | 20 | 20 | 72 | 24 | 2 [1,39] | 7 | 1.48 | 1.05 | 1.40 | 0.43 [1.11] | 0.015 (0.010) | 0.020 | 0.021 | 0.012 |
| 90 | 4.0 | 20 | 20 | 72 | 24 | 82 [1,2293] | 1 | 5.84 | 4.75 | 5.74 | 1.09 [1.90] | 0.065 (0.068) | 0.078 | 0.080 | 0.053 |
| 90 | 4.5 | 20 | 19 | 70 | 24 | 209 [1,26428] | 1 | 8.44 | 7.13 | 8.34 | 1.32 [1.91] | 0.097 (0.088) | 0.113 | 0.115 | 0.079 |
| 90 | 5.0 | 20 | 15 | 72 | 24 | 12826 [42,77047] | 0 | 12.57 | 10.78 | 12.46 | 1.79 [2.39] | 0.146 (0.156) | 0.169 | 0.171 | 0.120 |
| 90 | 6.0 | 20 | 3 | 75 | 25 | 112117 [41367,179718] | 0 | 16.74 | 15.01 | 16.64 | 1.73 [2.50] | 0.199 (0.200) | 0.220 | 0.222 | 0.167 |
| 120 | 3.5 | 20 | 20 | 93 | 31 | 2 [1,13] | 10 | 1.03 | 0.73 | 0.98 | 0.31 [1.72] | 0.007 (0.003) | 0.010 | 0.011 | 0.006 |
| 120 | 4.0 | 20 | 18 | 96 | 32 | 154 [5,5077] | 0 | 7.17 | 5.73 | 7.03 | 1.44 [2.43] | 0.058 (0.057) | 0.071 | 0.073 | 0.048 |
| 120 | 4.5 | 10 | 4 | 99 | 33 | 2804 [187,8241] | 0 | 11.16 | 9.45 | 11.02 | 1.72 [2.11] | 0.095 (0.097) | 0.111 | 0.113 | 0.079 |
| 120 | 5.0 | 10 | 0 | 99 | 33 | 6594 [4091,12296] | 0 | 12.75 | 10.92 | 12.61 | 1.84 [2.24] | 0.111 (0.110) | 0.128 | 0.130 | 0.091 |
| 120 | 6.0 | 10 | 0 | 102 | 34 | 14258 [7871,34303] | 0 | 13.85 | 12.09 | 13.72 | 1.77 [2.23] | 0.119 (0.118) | 0.135 | 0.137 | 0.101 |

### Table 2: backbone and marginals (P = lived packing)
| n | c | backbone frac mean | inst with backbone=1 | P-lessons greedy marg>0.9 | P-lessons greedy marg<0.1 | P-lessons uniform marg>0.9 | mean greedy marg of P-lessons | lessons in some cover (mean) | of which greedy marg>0.9 / <0.1 | spread of ln Pr_order over covers med [max] | log2(1/Pr[P_lived\|W]) − H∞ med |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 30 | 3.5 | 0.363 | 5 | 0.363 | 0.035 | 0.363 | 0.612 | 20.9 | 2.6 / 3.8 | 0.28 [0.77] | 0.02 |
| 30 | 4.0 | 0.173 | 2 | 0.173 | 0.062 | 0.173 | 0.430 | 32.4 | 1.2 / 9.3 | 0.63 [1.36] | 0.43 |
| 30 | 4.5 | 0.057 | 0 | 0.057 | 0.160 | 0.057 | 0.339 | 46.6 | 0.4 / 21.1 | 0.94 [1.59] | 0.41 |
| 30 | 5.0 | 0.029 | 0 | 0.029 | 0.365 | 0.029 | 0.207 | 81.0 | 0.2 / 52.1 | 1.45 [2.25] | 0.78 |
| 30 | 6.0 | 0.000 | 0 | 0.000 | 0.545 | 0.000 | 0.115 | 109.8 | 0.0 / 85.0 | 1.72 [2.38] | 0.94 |
| 45 | 3.5 | 0.326 | 5 | 0.326 | 0.038 | 0.326 | 0.589 | 39.6 | 3.5 / 10.7 | 0.57 [1.70] | 0.00 |
| 45 | 4.0 | 0.076 | 0 | 0.080 | 0.151 | 0.080 | 0.345 | 62.1 | 0.9 / 22.6 | 1.01 [1.56] | 0.62 |
| 45 | 4.5 | 0.014 | 0 | 0.014 | 0.270 | 0.014 | 0.219 | 103.7 | 0.1 / 60.8 | 1.61 [2.17] | 0.88 |
| 45 | 5.0 | 0.000 | 0 | 0.000 | 0.355 | 0.000 | 0.156 | 123.6 | 0.0 / 79.6 | 1.92 [2.67] | 0.83 |
| 45 | 6.0 | 0.000 | 0 | 0.000 | 0.548 | 0.000 | 0.112 | 163.3 | 0.0 / 126.4 | 2.19 [2.86] | 1.32 |
| 60 | 3.5 | 0.441 | 7 | 0.441 | 0.012 | 0.441 | 0.634 | 40.4 | 6.5 / 6.3 | 0.32 [1.77] | 0.15 |
| 60 | 4.0 | 0.210 | 4 | 0.210 | 0.165 | 0.210 | 0.419 | 88.8 | 3.0 / 39.4 | 1.13 [2.02] | 0.64 |
| 60 | 4.5 | 0.000 | 0 | 0.009 | 0.246 | 0.003 | 0.216 | 129.9 | 0.1 / 69.7 | 1.50 [2.24] | 1.11 |
| 60 | 5.0 | 0.000 | 0 | 0.000 | 0.424 | 0.000 | 0.135 | 179.1 | 0.0 / 121.0 | 2.34 [2.66] | 1.52 |
| 60 | 6.0 | 0.000 | 0 | 0.000 | 0.556 | 0.000 | 0.114 | 208.4 | 0.0 / 159.3 | 2.46 [2.98] | 1.60 |
| 75 | 3.5 | 0.424 | 7 | 0.429 | 0.038 | 0.424 | 0.638 | 58.0 | 8.2 / 16.7 | 0.41 [1.92] | 0.19 |
| 75 | 4.0 | 0.149 | 2 | 0.149 | 0.209 | 0.149 | 0.356 | 129.7 | 2.9 / 62.7 | 1.43 [2.50] | 0.70 |
| 75 | 4.5 | 0.005 | 0 | 0.005 | 0.297 | 0.005 | 0.193 | 178.7 | 0.1 / 104.2 | 2.21 [2.83] | 1.47 |
| 75 | 5.0 | 0.000 | 0 | 0.000 | 0.373 | 0.000 | 0.161 | 216.2 | 0.0 / 143.9 | 2.37 [3.12] | 1.31 |
| 75 | 6.0 | 0.000 | 0 | 0.000 | 0.553 | 0.000 | 0.104 | 266.3 | 0.1 / 204.7 | 2.68 [3.38] | 1.79 |
| 90 | 3.5 | 0.430 | 7 | 0.436 | 0.037 | 0.430 | 0.684 | 59.0 | 10.2 / 10.8 | 0.66 [1.69] | 0.00 |
| 90 | 4.0 | 0.052 | 1 | 0.052 | 0.175 | 0.052 | 0.278 | 170.4 | 1.2 / 83.5 | 1.58 [3.01] | 0.92 |
| 90 | 4.5 | 0.050 | 1 | 0.050 | 0.326 | 0.050 | 0.224 | 201.3 | 1.1 / 114.5 | 2.17 [2.91] | 1.39 |
| 90 | 5.0 | 0.002 | 0 | 0.002 | 0.405 | 0.002 | 0.146 | 252.1 | 0.1 / 164.8 | 2.60 [3.09] | 1.61 |
| 90 | 6.0 | 0.012 | 0 | 0.014 | 0.601 | 0.014 | 0.112 | 285.4 | 1.7 / 205.9 | 2.51 [3.04] | 1.76 |
| 120 | 3.5 | 0.538 | 10 | 0.545 | 0.014 | 0.538 | 0.729 | 65.2 | 16.6 / 7.2 | 0.04 [2.49] | 0.00 |
| 120 | 4.0 | 0.004 | 0 | 0.006 | 0.214 | 0.009 | 0.236 | 247.5 | 0.2 / 128.2 | 2.32 [2.95] | 0.85 |
| 120 | 4.5 | 0.009 | 0 | 0.009 | 0.365 | 0.009 | 0.167 | 305.3 | 0.9 / 185.1 | 2.69 [3.22] | 1.68 |
| 120 | 5.0 | 0.012 | 0 | 0.012 | 0.528 | 0.012 | 0.120 | 305.1 | 2.4 / 186.7 | 2.92 [3.33] | 2.24 |
| 120 | 6.0 | 0.015 | 0 | 0.015 | 0.658 | 0.015 | 0.091 | 302.1 | 5.9 / 188.6 | 2.81 [3.41] | 1.46 |

### Table 3: parity bias |Pr[h(P)=1 | W] − 1/2|, h = XOR of public random lesson bits over P (32 independent hashes per instance)
| n | c | greedy: hash0 med | hash0 90th pct | hash0 max | mean over 32 hashes | inst with hash0 bias<0.05 | uniform: hash0 med | mean over 32 | inst with Z=1 (bias 0.5) |
|---|---|---|---|---|---|---|---|---|---|
| 30 | 3.5 | 0.500 | 0.500 | 0.500 | 0.272 | 4/20 | 0.500 | 0.265 | 5 |
| 30 | 4.0 | 0.187 | 0.500 | 0.500 | 0.198 | 3/20 | 0.232 | 0.190 | 2 |
| 30 | 4.5 | 0.098 | 0.207 | 0.384 | 0.135 | 4/20 | 0.115 | 0.131 | 0 |
| 30 | 5.0 | 0.019 | 0.148 | 0.500 | 0.069 | 15/20 | 0.020 | 0.066 | 0 |
| 30 | 6.0 | 0.009 | 0.078 | 0.096 | 0.027 | 15/20 | 0.013 | 0.026 | 0 |
| 45 | 3.5 | 0.163 | 0.500 | 0.500 | 0.261 | 5/20 | 0.133 | 0.247 | 5 |
| 45 | 4.0 | 0.087 | 0.310 | 0.500 | 0.142 | 7/20 | 0.074 | 0.133 | 0 |
| 45 | 4.5 | 0.031 | 0.189 | 0.500 | 0.074 | 14/20 | 0.030 | 0.068 | 0 |
| 45 | 5.0 | 0.022 | 0.067 | 0.260 | 0.037 | 16/20 | 0.018 | 0.036 | 0 |
| 45 | 6.0 | 0.005 | 0.014 | 0.056 | 0.012 | 19/20 | 0.003 | 0.011 | 0 |
| 60 | 3.5 | 0.201 | 0.500 | 0.500 | 0.293 | 4/20 | 0.250 | 0.286 | 7 |
| 60 | 4.0 | 0.067 | 0.500 | 0.500 | 0.172 | 8/20 | 0.087 | 0.171 | 4 |
| 60 | 4.5 | 0.041 | 0.153 | 0.195 | 0.059 | 11/20 | 0.040 | 0.055 | 0 |
| 60 | 5.0 | 0.009 | 0.026 | 0.036 | 0.012 | 20/20 | 0.005 | 0.011 | 0 |
| 60 | 6.0 | 0.005 | 0.011 | 0.018 | 0.006 | 20/20 | 0.002 | 0.004 | 0 |
| 75 | 3.5 | 0.396 | 0.500 | 0.500 | 0.309 | 3/20 | 0.357 | 0.297 | 7 |
| 75 | 4.0 | 0.040 | 0.210 | 0.500 | 0.125 | 13/20 | 0.035 | 0.120 | 2 |
| 75 | 4.5 | 0.013 | 0.161 | 0.298 | 0.040 | 16/20 | 0.015 | 0.037 | 0 |
| 75 | 5.0 | 0.008 | 0.066 | 0.181 | 0.018 | 17/20 | 0.005 | 0.016 | 0 |
| 75 | 6.0 | 0.004 | 0.007 | 0.013 | 0.004 | 20/20 | 0.001 | 0.001 | 0 |
| 90 | 3.5 | 0.310 | 0.500 | 0.500 | 0.325 | 0/20 | 0.190 | 0.299 | 7 |
| 90 | 4.0 | 0.034 | 0.167 | 0.500 | 0.087 | 11/20 | 0.025 | 0.085 | 1 |
| 90 | 4.5 | 0.020 | 0.178 | 0.500 | 0.064 | 15/20 | 0.016 | 0.060 | 1 |
| 90 | 5.0 | 0.007 | 0.024 | 0.033 | 0.013 | 20/20 | 0.003 | 0.009 | 0 |
| 90 | 6.0 | 0.008 | 0.018 | 0.020 | 0.007 | 20/20 | 0.001 | 0.001 | 0 |
| 120 | 3.5 | 0.500 | 0.500 | 0.500 | 0.356 | 2/20 | 0.500 | 0.341 | 10 |
| 120 | 4.0 | 0.041 | 0.116 | 0.285 | 0.059 | 14/20 | 0.040 | 0.051 | 0 |
| 120 | 4.5 | 0.006 | 0.011 | 0.012 | 0.012 | 10/10 | 0.005 | 0.010 | 0 |
| 120 | 5.0 | 0.007 | 0.015 | 0.018 | 0.009 | 10/10 | 0.005 | 0.005 | 0 |
| 120 | 6.0 | 0.006 | 0.013 | 0.023 | 0.008 | 10/10 | 0.002 | 0.003 | 0 |

### Table 4: trend of H∞/|W| (mean over instances) by c across n
| c | n=30 | n=45 | n=60 | n=75 | n=90 | n=120 |
|---|---|---|---|---|---|---|
| 3.5 | 0.063 | 0.045 | 0.028 | 0.024 | 0.015 | 0.007 |
| 4.0 | 0.094 | 0.078 | 0.065 | 0.069 | 0.065 | 0.058 |
| 4.5 | 0.129 | 0.148 | 0.111 | 0.113 | 0.097 | 0.095 |
| 5.0 | 0.217 | 0.183 | 0.184 | 0.162 | 0.146 | 0.111 |
| 6.0 | 0.301 | 0.271 | 0.254 | 0.248 | 0.199 | 0.119 |

(log2Z/|W| for comparison)
| 3.5 | 0.071 | 0.055 | 0.034 | 0.031 | 0.021 | 0.011 |
| 4.0 | 0.110 | 0.095 | 0.079 | 0.082 | 0.080 | 0.073 |
| 4.5 | 0.153 | 0.173 | 0.132 | 0.137 | 0.115 | 0.113 |
| 5.0 | 0.252 | 0.215 | 0.217 | 0.186 | 0.171 | 0.130 |
| 6.0 | 0.344 | 0.308 | 0.287 | 0.277 | 0.222 | 0.137 |

(backbone fraction mean)
| 3.5 | 0.363 | 0.326 | 0.441 | 0.424 | 0.430 | 0.538 |
| 4.0 | 0.173 | 0.076 | 0.210 | 0.149 | 0.052 | 0.004 |
| 4.5 | 0.057 | 0.014 | 0.000 | 0.005 | 0.050 | 0.009 |
| 5.0 | 0.029 | 0.000 | 0.000 | 0.000 | 0.002 | 0.012 |
| 6.0 | 0.000 | 0.000 | 0.000 | 0.000 | 0.012 | 0.015 |

(method / timing) 
(30, 3.5) Counter({'exact': 20}) tenum med 0.005 tw med 0.0
(30, 4.0) Counter({'exact': 20}) tenum med 0.01 tw med 0.01
(30, 4.5) Counter({'exact': 20}) tenum med 0.005 tw med 0.0
(30, 5.0) Counter({'exact': 20}) tenum med 0.01 tw med 0.01
(30, 6.0) Counter({'exact': 20}) tenum med 0.02 tw med 0.02
(45, 3.5) Counter({'exact': 20}) tenum med 0.01 tw med 0.01
(45, 4.0) Counter({'exact': 20}) tenum med 0.0 tw med 0.0
(45, 4.5) Counter({'exact': 20}) tenum med 0.01 tw med 0.035
(45, 5.0) Counter({'exact': 20}) tenum med 0.01 tw med 0.07
(45, 6.0) Counter({'exact': 20}) tenum med 0.15000000000000002 tw med 1.855
(60, 3.5) Counter({'exact': 20}) tenum med 0.01 tw med 0.015
(60, 4.0) Counter({'exact': 20}) tenum med 0.01 tw med 0.095
(60, 4.5) Counter({'exact': 20}) tenum med 0.01 tw med 0.22000000000000003
(60, 5.0) Counter({'exact': 19, 'IS+exact-top': 1}) tenum med 0.11499999999999999 tw med 7.015000000000001
(60, 6.0) Counter({'exact': 16, 'IS+exact-top': 4}) tenum med 0.435 tw med 32.43
(75, 3.5) Counter({'IS+exact-top': 19, 'IS': 1}) tenum med 0.0 tw med 0.10500000000000001
(75, 4.0) Counter({'IS+exact-top': 20}) tenum med 0.02 tw med 1.955
(75, 4.5) Counter({'IS+exact-top': 18, 'IS': 2}) tenum med 0.10500000000000001 tw med 5.4399999999999995
(75, 5.0) Counter({'IS+exact-top': 16, 'IS': 4}) tenum med 1.4849999999999999 tw med 50.065
(75, 6.0) Counter({'IS+exact-top': 16, 'IS': 4}) tenum med 25.155 tw med 82.52000000000001
(90, 3.5) Counter({'IS': 20}) tenum med 0.015 tw med 1.38
(90, 4.0) Counter({'IS': 20}) tenum med 0.175 tw med 23.23
(90, 4.5) Counter({'IS': 20}) tenum med 0.245 tw med 22.325
(90, 5.0) Counter({'IS': 20}) tenum med 6.395 tw med 43.855000000000004
(90, 6.0) Counter({'IS': 20}) tenum med 31.255 tw med 49.480000000000004
(120, 3.5) Counter({'IS': 20}) tenum med 0.045 tw med 0.875
(120, 4.0) Counter({'IS': 20}) tenum med 1.6 tw med 19.05
(120, 4.5) Counter({'IS': 10}) tenum med 30.04 tw med 64.21000000000001
(120, 5.0) Counter({'IS': 10}) tenum med 30.12 tw med 86.285
(120, 6.0) Counter({'IS': 10}) tenum med 30.270000000000003 tw med 84.125

### Table 5: slope of H∞ and log₂Z against |W| (OLS pooled over n, complete instances only; mostly between-n variation), bits per port of W
| c | n range | inst | slope dH∞/d|W| | slope dlog2Z/d|W| | first-moment φ*/ln2 (RESULTS M2) | mean gap log2Z−H∞ by n |
|---|---|---|---|---|---|---|
| 3.5 | 45–120 | 100 | -0.009 | -0.008 | nan | 30:0.19 45:0.37 60:0.30 75:0.38 90:0.43 120:0.31 |
| 3.5 | 60–120 | 80 | -0.007 | -0.005 | nan | 30:0.19 45:0.37 60:0.30 75:0.38 90:0.43 120:0.31 |
| 4.0 | 45–120 | 98 | 0.050 | 0.065 | 0.046 | 30:0.40 45:0.62 60:0.68 75:0.83 90:1.09 120:1.42 |
| 4.0 | 60–120 | 78 | 0.052 | 0.069 | 0.046 | 30:0.40 45:0.62 60:0.68 75:0.83 90:1.09 120:1.42 |
| 4.5 | 45–120 | 83 | 0.069 | 0.086 | 0.108 | 30:0.57 45:0.92 60:0.99 75:1.45 90:1.31 120:1.88 |
| 4.5 | 60–120 | 63 | 0.088 | 0.107 | 0.108 | 30:0.57 45:0.92 60:0.99 75:1.45 90:1.31 120:1.88 |
| 5.0 | 45–90 | 74 | 0.115 | 0.133 | 0.166 | 30:0.90 45:1.18 60:1.60 75:1.53 90:1.85 |
| 5.0 | 60–90 | 54 | 0.096 | 0.109 | 0.166 | 30:0.90 45:1.18 60:1.60 75:1.53 90:1.85 |
| 6.0 | 45–90 | 56 | 0.194 | 0.214 | nan | 30:1.11 45:1.38 60:1.63 75:1.93 90:1.87 |
| 6.0 | 60–90 | 36 | 0.201 | 0.216 | nan | 30:1.11 45:1.38 60:1.63 75:1.93 90:1.87 |

### Table 6: cells with capped enumeration — Knuth random-probe estimate of Z (5,000 probes; 20,000 for the first two) and the implied H∞
| n | c | capped inst | log2 Z_enum mean (capped inst) | log2 Ẑ_Knuth mean (capped inst) | rel. s.e. of Ẑ med | H∞/\|W\| as measured (all inst) | H∞/\|W\| with Ẑ for capped inst: log2 Ẑ − (log2 Z_enum − H∞_enum) |
|---|---|---|---|---|---|---|---|
| 60 | 6.0 | 1 (1 probed) | 19.93 | 20.47 | 0.11 | 0.254 | 0.254 |
| 75 | 5.0 | 1 (1 probed) | 18.51 | 19.34 | 0.36 | 0.162 | 0.162 |
| 75 | 6.0 | 6 (6 probed) | 19.15 | 21.12 | 0.31 | 0.248 | 0.257 |
| 90 | 4.5 | 1 (1 probed) | 14.69 | 20.50 | 0.93 | 0.097 | 0.100 |
| 90 | 5.0 | 5 (5 probed) | 15.81 | 18.57 | 0.53 | 0.146 | 0.155 |
| 90 | 6.0 | 17 (17 probed) | 16.88 | 22.73 | 0.45 | 0.199 | 0.263 |
| 120 | 4.0 | 2 (2 probed) | 12.24 | 12.24 | nan | 0.058 | 0.058 |
| 120 | 4.5 | 6 (6 probed) | 11.93 | 12.67 | nan | 0.095 | 0.100 |
| 120 | 5.0 | 10 (10 probed) | 12.75 | 15.83 | nan | 0.111 | 0.142 |
| 120 | 6.0 | 10 (10 probed) | 13.85 | 29.39 | 0.78 | 0.119 | 0.271 |
