import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.SetTheory.Cardinal.Finite

/-! # Planted reads: adaptive local reads, shared circuits and the tail over the centres

Formalises the deterministic and finite-probability parts of §4 of the note on the direct
product for inverting the whole word. The note bounds the success of a decoder that receives
the whole public word `Y`, `a` bits of arbitrary advice `A(Y)`, local computations that read
adaptively at most `L` public symbols each, and an `AC⁰[2]` circuit of size `S` and depth `h`
combining them: the probability of restoring at least `q r` of the `r` centre letters is at
most `min {1, (100/99) 2^a e^{-r D(q‖p)}}`. The direct product bound of §2 (for fixed
polynomials `Q_i` of degree at most `d`, `Pr[Q_i = f_i for all i ∈ I] ≤ p^{|I|}`) is not proved
here: it enters as an explicit hypothesis. The chain is: a decision tree of depth `L` with
one-bit queries is a polynomial of degree at most `L`; the circuit is approximated by
polynomials of degree at most `max(1, L) k^h`, exact on every fixed input with probability at
least `99/100`; for fixed polynomials the moment bound gives the Chernoff tail; the
approximation, the union over the advice and the average over the masks give the final bound.

Setting.
- Probability. `Ω` is a finite type with weights `μ : Ω → ℝ`; `IsProb μ` says `μ ≥ 0` and
  `∑ μ = 1`; `prob μ E = ∑_{ω ∈ E} μ ω` for `E : Set Ω`; `unif Ω` is the uniform weight.
- Moment and tail. `C : Ω → Finset (Fin r)` is the set of the correct blocks, `J = |C ω|`, and
  `{ω | I ⊆ C ω}` is the note's `E_I`; for events `E : Fin r → Set Ω`,
  `hits E ω = {i | ω ∈ E i}`. `kl q p = D(q‖p) = q ln(q/p) + (1 - q) ln((1 - q)/(1 - p))`.
- Cube. For a commutative ring `K` (`ZMod 2`, `F₄`, …), `bit x j ∈ {0, 1} ⊆ K` is the
  coordinate `x_j` of `x : Fin n → Bool`, `mono T = x_T = ∏_{j ∈ T} x_j`, and `lowDeg K n L`
  is the span of the `x_T` with `|T| ≤ L` among the functions `(Fin n → Bool) → K`: the
  functions of degree at most `L` on the cube. `DTree n K` are binary decision trees
  (`node j t₀ t₁` queries `x_j`). `QTree Q A K` are adaptive query trees over an alphabet `A`,
  where the query `q` reads the symbol `ans q x`, and `DepthLE t L` bounds the number of
  queries on every path.
- Approximation of `OR`. Over `F₂ = ZMod 2`, `orBit v = 1 - ∏_i (1 - v_i) = OR(v)` and
  `orApprox S v = 1 - ∏_{t < k} (1 - ∑_{i ∈ S_t} v_i)` for `k` subsets `S_t`. `Gate w` is an
  `AND`, `OR` or `XOR` of a set of wires among `Fin w`, or a `NOT` of one wire; `Gate.eval` is
  its value and `Gate.approx S` its approximation (`orApprox` for `OR`, its dual for `AND`,
  `XOR` and `NOT` exact). `Circ N h w` are layered circuits with `N` inputs, depth `h` and `w`
  wires: each layer adds gates reading any wire already present (inputs or earlier gates), so
  outputs are shared and layers may be skipped. `Circ.size` is the number `S` of gates,
  `Circ.Rand k C` the coins (`k` subsets of its input wires for every gate),
  `Circ.approxEval` the approximate circuit, and `Circ.Good k C ρ v` says that every gate,
  fed with its true inputs on `v`, is approximated exactly by its coins.

Main results
1. Moment and tail (§4). `one_add_pow_card` : `(1 + s)^{|H|} = ∑_{I ⊆ H} s^{|I|}`;
   **`moment_le`** : if `Pr[I ⊆ C] ≤ p^{|I|}` for every `I`, then
   `E[(1 + s)^J] ≤ (1 + p s)^r` for `s ≥ 0`; `prob_mul_rpow_le` (Markov); **`tail_le`** :
   `Pr[J ≥ t] ≤ (1 + p s)^r / (1 + s)^t` for every real `t`; `chernoff_eq` : the choice
   `s = (q - p)/(p (1 - q))` gives `e^{-r D(q‖p)}`; **`tail_chernoff`** :
   `Pr[J ≥ q r] ≤ e^{-r D(q‖p)}` for `0 < p < q < 1`; **`tail_all`** : `Pr[J ≥ r] ≤ p^r`;
   `kl_one`, `exp_neg_mul_log_inv` : this is the limit `D(1‖p) = ln (1/p)`. For events:
   `mem_hits`, `setOf_subset_hits`, `moment_le_events`, `tail_chernoff_events`.
2. Advice, approximation and the combined bound (§4). `prob_biUnion_le` (union bound);
   **`prob_advice_le`**, `prob_advice_bits_le` : if every advice value is bad with probability
   at most `η`, the advice actually given is bad with probability at most `2^a η`;
   **`mul_prob_le_of_approx`**, **`prob_le_of_approx`** : if on every input the approximator
   agrees with the true decoder with probability at least `99/100`, and every fixed
   approximator is bad with probability at most `η`, the true decoder is bad with probability
   at most `(100/99) η`; `prob_prod_le`, `isProb_prod` (average over the masks);
   **`combined_bound`** : `Pr_{m, x}[the decoder gets ≥ q r centres right] ≤
   min {1, (100/99) 2^a e^{-r D(q‖p)}}`; `advice_lower_bound` : success probability `τ > 0`
   forces `a ln 2 ≥ r D(q‖p) + ln τ - ln (100/99)`.
3. Degree on the cube and decision trees (§4). `mono_apply`, `mono_union`
   (`x_S x_T = x_{S ∪ T}`); **`mul_mem_lowDeg`** : degrees add under products;
   `const_mem_lowDeg`, `bit_mem_lowDeg`, `sum_mem_lowDeg`, `prod_mem_lowDeg`;
   **`ite_mem_lowDeg`** : the interpolation `(1 - x_j) P₀ + x_j P₁` raises the degree by at
   most one; `mem_lowDeg_one` : a function of one coordinate has degree at most one;
   `mem_lowDeg_max_one` : the inputs of the circuit have degree at most `max(1, L)`;
   **`mem_lowDeg_iff`** : degree at most `L` means `f = ∑_T c_T x_T` with `c_T = 0` for
   `|T| > L`. **`DTree.eval_mem_lowDeg`**, **`DTree.exists_poly`** : a decision tree of depth
   at most `L`, of any size, computes a polynomial of degree at most `L`;
   **`QTree.eval_mem_lowDeg`** : the same for adaptive query trees over any alphabet, when
   every query reveals at most one bit.
4. Approximation of the circuit (§4). `zmod_two_cases`, `orBit_eq`, `toggle`, `sum_toggle`;
   **`two_mul_card_even`** : for `v ≠ 0`, exactly half of the subsets `S` have
   `∑_{i ∈ S} v_i = 0`; `orApprox_zero`, `orApprox_ne_iff`;
   **`two_pow_mul_card_orApprox_ne`** : over `k` independent uniform subsets the
   approximation differs from `OR(v)` with probability exactly `2^{-k}` if `v ≠ 0`, never if
   `v = 0`; `hundred_mul_le_two_pow` : `k = max(1, ⌈log₂(100 max(1, S))⌉)` gives
   `100 S ≤ 2^k`; **`orApprox_mem_lowDeg`** : degree at most `k D` on inputs of degree at most
   `D`. Gates: `Gate.eval_or`, `Gate.eval_and`, `Gate.two_pow_mul_card_approx_ne_le`,
   `Gate.approx_mem_lowDeg`. Counting: `natCard_marginal`, `natCard_or_le`,
   `natCard_exists_le`, `natCard_fst`, `natCard_snd`, `Gate.two_pow_mul_natCard_le`,
   `two_pow_mul_natCard_layer_le`. Circuits: **`Circ.approxEval_eq_of_good`** : if every gate
   is right on its true inputs, the approximate circuit is the circuit;
   **`Circ.two_pow_mul_natCard_bad_le`** (union bound over the gates) : on every fixed input
   `2^k #{bad coins} ≤ S #{coins}`; **`Circ.prob_good_ge`** : all gates are right with
   probability at least `99/100` when `100 S ≤ 2^k`; **`Circ.approxEval_mem_lowDeg`** : on
   inputs of degree at most `d₀`, every wire has degree at most `d₀ k^h` for all coins;
   **`Circ.razborov_smolensky`** : both, with `d₀ = max(1, L)` and the note's `k`.

Comparison with the note
- The moment bound holds for any weights; only Markov uses `μ ≥ 0`. The threshold `q r` is
  real and `(1 + s)^{q r}` a real power. The optimal `s` is used to reach `e^{-r D(q‖p)}`; its
  optimality is not needed and not proved. The case `q = 1` is the hypothesis for `I = Fin r`.
- The approximation step is the note's averaging: `mul_prob_le_of_approx` holds for any event,
  hence also for the note's "agreement on each `I` is at most `(100/99) p^{|I|}`".
  `combined_bound` follows the note's order: fixed polynomials (`tail_chernoff`), pointwise
  approximation, union over the `2^a` advice values, average over the masks; the masks, the
  planted bits and the coins are independent finite probability spaces. Its agreement
  hypothesis, `T ⊆ C` with probability at least `99/100` over the coins on every input, is
  what the circuit part provides: on good coins the approximate circuit outputs the true
  symbols (`Circ.approxEval_eq_of_good`), so every centre that the decoder gets right is a
  block where `Q_i = f_i`.
- Decision trees have leaves in any commutative ring. In `QTree.eval_mem_lowDeg` the note's
  "each query to `Y` reveals at most one planted bit" is the hypothesis `hans`: at fixed masks
  the answer to every query is a function of one coordinate `x_j` (or constant). The size of
  the tree and of the alphabet do not enter.
- The circuit model is layered with skips and unbounded fan-in; every circuit of depth `h`
  fits it by putting each gate at the layer of its depth, with the same size. The advice bits
  enter as constant inputs and the public bits as inputs of degree at most one, so all inputs
  have degree at most `max(1, L)`. The union bound runs over the gates on their true inputs,
  as in the note, with independent coins for every gate.
- `lowDeg` is the notion of degree on the cube used in `DirectProduct.lean` (the span of the
  multilinear monomials); it is restated here because that file is not imported.
- The gauge of §3 is not formalised here. The planting covers the whole ball: every
  constraint of a non-terminal variable of the ball is internal and labelled, and each child
  triple of a variable with prefix `s` labels its two children `s0` and `s1`. That labelling,
  its exponent algebra and the side constraints are formalised in `DirectProduct.lean`
  (Part G).

Not formalised
- The direct product bound of §2 (here the hypothesis `hdp` of `combined_bound`; it is proved
  in `DirectProduct.lean`). The gauge of §3: its labelling and exponent algebra are in
  `DirectProduct.lean` (Part G); the bijection of the fresh masks and the joint uniformity of
  the letters for fixed `x` are not formalised here.
- The passage from the public word to the cube at fixed masks: that each query reveals at most
  one planted bit is the hypothesis `hans`, and the one-hot encoding of the proposed symbols
  into `Q_i` over `F₄` ("every right symbol gives exactly `f_i`") is the hypothesis
  `hagree`.
- The host: tree balls, separated centres, collisions in the configuration model, greedy
  selection, simplicity conditioning (§3).
- The asymptotics: `L, B = polylog(n)`, `r ≥ n/(log n)^C`, `d² ≪ B`,
  `p ≤ 1/2 + O((d + 1)/√B)`, `q = 1 - o(1)` and the rate `a ≥ [1 - H₂(q) - o(1)] r` (only the
  non-asymptotic `advice_lower_bound` is proved), and the transfer of §5.

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only.
The direct product bound and the agreement of the approximation are explicit hypotheses of
`combined_bound`; one-bit queries are an explicit hypothesis of `QTree.eval_mem_lowDeg`.
-/

namespace PlantedReads

open Finset

/-! ## Part A. Finite probability spaces -/

section Prob

variable {Ω : Type*} [Fintype Ω]

/-- The probability `Pr[E] = ∑_{ω ∈ E} μ ω` of an event `E` under the weights `μ`. -/
noncomputable def prob (μ : Ω → ℝ) (E : Set Ω) : ℝ := ∑ ω, E.indicator μ ω

/-- Weights of a finite probability space: nonnegative, of total mass one. -/
structure IsProb (μ : Ω → ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ μ ω
  sum_eq_one : ∑ ω, μ ω = 1

/-- Probabilities are nonnegative for nonnegative weights. -/
theorem prob_nonneg {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (E : Set Ω) : 0 ≤ prob μ E :=
  sum_nonneg fun ω _ => Set.indicator_nonneg (fun ω _ => hμ ω) ω

/-- Probability is monotone for nonnegative weights. -/
theorem prob_mono {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {E F : Set Ω} (h : E ⊆ F) :
    prob μ E ≤ prob μ F :=
  sum_le_sum fun ω _ => Set.indicator_le_indicator_of_subset h hμ ω

/-- The whole space has probability the total mass. -/
theorem prob_univ (μ : Ω → ℝ) : prob μ Set.univ = ∑ ω, μ ω := by
  simp [prob]

/-- Probabilities are at most one. -/
theorem prob_le_one {μ : Ω → ℝ} (hμ : IsProb μ) (E : Set Ω) : prob μ E ≤ 1 := by
  rw [← hμ.sum_eq_one, ← prob_univ]
  exact prob_mono hμ.nonneg (Set.subset_univ E)

/-- `Pr[E] + Pr[Eᶜ]` is the total mass. -/
theorem prob_add_compl (μ : Ω → ℝ) (E : Set Ω) : prob μ E + prob μ Eᶜ = ∑ ω, μ ω := by
  rw [prob, prob, ← sum_add_distrib]
  exact sum_congr rfl fun ω _ => congrFun (Set.indicator_self_add_compl E μ) ω

/-- **The union bound.** -/
theorem prob_biUnion_le {ι : Type*} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (s : Finset ι)
    (E : ι → Set Ω) : prob μ (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, prob μ (E i) := by
  classical
  simp only [prob]
  rw [sum_comm]
  refine sum_le_sum fun ω _ => ?_
  by_cases hω : ω ∈ ⋃ i ∈ s, E i
  · obtain ⟨i, hi, hωi⟩ := Set.mem_iUnion₂.1 hω
    rw [Set.indicator_of_mem hω]
    calc μ ω = (E i).indicator μ ω := (Set.indicator_of_mem hωi μ).symm
      _ ≤ ∑ j ∈ s, (E j).indicator μ ω :=
        single_le_sum (f := fun j => (E j).indicator μ ω)
          (fun j _ => Set.indicator_nonneg (fun ω _ => hμ ω) ω) hi
  · rw [Set.indicator_of_notMem hω]
    exact sum_nonneg fun j _ => Set.indicator_nonneg (fun ω _ => hμ ω) ω

/-- The uniform weights on a finite type. -/
noncomputable def unif (Ω : Type*) [Fintype Ω] : Ω → ℝ := fun _ => 1 / Fintype.card Ω

/-- The uniform weights form a probability space. -/
theorem isProb_unif (Ω : Type*) [Fintype Ω] [Nonempty Ω] : IsProb (unif Ω) where
  nonneg _ := by unfold unif; positivity
  sum_eq_one := by
    simp only [unif, sum_const, card_univ, nsmul_eq_mul]
    have : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
    field_simp

/-- Uniform probability is a proportion: `Pr[E] = |E| / |Ω|`. -/
theorem prob_unif (E : Set Ω) : prob (unif Ω) E = Nat.card E / Fintype.card Ω := by
  classical
  have h : ∀ ω, E.indicator (unif Ω) ω = if ω ∈ E then 1 / (Fintype.card Ω : ℝ) else 0 :=
    fun ω => by simp [Set.indicator_apply, unif]
  rw [prob]
  simp_rw [h]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, Nat.card_eq_card_toFinset]
  simp [div_eq_mul_inv]

end Prob

/-! ## Part B. The moment bound and the tail (§4) -/

section Moment

variable {Ω : Type*} [Fintype Ω] {r : ℕ}

/-- `(1 + s)^{|H|} = ∑_{I ⊆ H} s^{|I|}`. -/
theorem one_add_pow_card (s : ℝ) (H : Finset (Fin r)) :
    (1 + s) ^ #H = ∑ I ∈ H.powerset, s ^ #I := by
  rw [add_comm, ← sum_pow_mul_eq_add_pow]
  simp

/-- **The moment bound** (§4): if every intersection `⋂_{i ∈ I} E_i` (here
`{ω | I ⊆ C ω}`) has probability at most `p^{|I|}`, then `E[(1 + s)^J] ≤ (1 + p s)^r` for
`J = |C|` and `s ≥ 0`. -/
theorem moment_le {μ : Ω → ℝ} (C : Ω → Finset (Fin r)) {p s : ℝ} (hs : 0 ≤ s)
    (hC : ∀ I : Finset (Fin r), prob μ {ω | I ⊆ C ω} ≤ p ^ #I) :
    ∑ ω, μ ω * (1 + s) ^ #(C ω) ≤ (1 + p * s) ^ r := by
  classical
  have key : ∀ ω, μ ω * (1 + s) ^ #(C ω) =
      ∑ I : Finset (Fin r), s ^ #I * {ω' | I ⊆ C ω'}.indicator μ ω := by
    intro ω
    rw [one_add_pow_card, mul_sum]
    have hp : (C ω).powerset = univ.filter fun I => I ⊆ C ω := by
      ext I; simp
    rw [hp, sum_filter]
    refine sum_congr rfl fun I _ => ?_
    by_cases h : I ⊆ C ω
    · rw [Set.indicator_of_mem (by exact h)]; simp [h]; ring
    · rw [Set.indicator_of_notMem (by exact h)]; simp [h]
  calc ∑ ω, μ ω * (1 + s) ^ #(C ω)
      = ∑ I : Finset (Fin r), s ^ #I * prob μ {ω | I ⊆ C ω} := by
        simp_rw [key]
        rw [sum_comm]
        simp [prob, mul_sum]
    _ ≤ ∑ I : Finset (Fin r), s ^ #I * p ^ #I :=
        sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (hC I) (pow_nonneg hs _)
    _ = (1 + p * s) ^ r := by
        have := sum_pow_mul_eq_add_pow (p * s) 1 (univ : Finset (Fin r))
        rw [powerset_univ, card_univ, Fintype.card_fin] at this
        rw [add_comm, ← this]
        exact sum_congr rfl fun I _ => by rw [one_pow, mul_one, mul_pow, mul_comm]

/-- **Markov's inequality** for `(1 + s)^J` at a real threshold `t`. -/
theorem prob_mul_rpow_le {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (J : Ω → ℕ) {s : ℝ} (hs : 0 ≤ s)
    (t : ℝ) : prob μ {ω | t ≤ J ω} * (1 + s) ^ t ≤ ∑ ω, μ ω * (1 + s) ^ J ω := by
  rw [prob, sum_mul]
  refine sum_le_sum fun ω _ => ?_
  by_cases h : t ≤ J ω
  · rw [Set.indicator_of_mem (by exact h)]
    refine mul_le_mul_of_nonneg_left ?_ (hμ ω)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) h
  · rw [Set.indicator_of_notMem (by exact h), zero_mul]
    exact mul_nonneg (hμ ω) (pow_nonneg (by linarith) _)

/-- **The tail bound** (§4): `Pr[J ≥ t] ≤ (1 + p s)^r / (1 + s)^t` for `s ≥ 0`. -/
theorem tail_le {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (C : Ω → Finset (Fin r)) {p s : ℝ}
    (hs : 0 ≤ s) (hC : ∀ I : Finset (Fin r), prob μ {ω | I ⊆ C ω} ≤ p ^ #I) (t : ℝ) :
    prob μ {ω | t ≤ #(C ω)} ≤ (1 + p * s) ^ r / (1 + s) ^ t := by
  have hpos : 0 < (1 + s) ^ t := Real.rpow_pos_of_pos (by linarith) t
  rw [le_div_iff₀ hpos]
  exact (prob_mul_rpow_le hμ (fun ω => #(C ω)) hs t).trans (moment_le C hs hC)

/-- The binary divergence `D(q‖p) = q ln(q/p) + (1 - q) ln((1 - q)/(1 - p))`. -/
noncomputable def kl (q p : ℝ) : ℝ :=
  q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p))

/-- The optimal choice `s = (q - p)/(p (1 - q))` turns the tail bound into
`exp (-r D(q‖p))`. -/
theorem chernoff_eq {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1) (r : ℕ) :
    (1 + p * ((q - p) / (p * (1 - q)))) ^ r / (1 + (q - p) / (p * (1 - q))) ^ (q * r) =
      Real.exp (-(r * kl q p)) := by
  have h1q : 0 < 1 - q := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hq0 : 0 < q := by linarith
  have e1 : 1 + p * ((q - p) / (p * (1 - q))) = (1 - p) / (1 - q) := by
    field_simp; ring
  have e2 : 1 + (q - p) / (p * (1 - q)) = q * (1 - p) / (p * (1 - q)) := by
    field_simp; ring
  have hA : 0 < (1 - p) / (1 - q) := div_pos h1p h1q
  have hB : 0 < q * (1 - p) / (p * (1 - q)) := div_pos (mul_pos hq0 h1p) (mul_pos hp h1q)
  rw [e1, e2, Real.rpow_def_of_pos hB, ← Real.exp_log hA, ← Real.exp_nat_mul,
    ← Real.exp_sub]
  congr 1
  rw [kl, Real.log_div h1p.ne' h1q.ne', Real.log_div (mul_pos hq0 h1p).ne'
    (mul_pos hp h1q).ne', Real.log_mul hq0.ne' h1p.ne', Real.log_mul hp.ne' h1q.ne',
    Real.log_div hq0.ne' hp.ne', Real.log_div h1q.ne' h1p.ne']
  ring

/-- **The Chernoff form** (§4): for `0 < p < q < 1`,
`Pr[J ≥ q r] ≤ exp (-r D(q‖p))`. -/
theorem tail_chernoff {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (C : Ω → Finset (Fin r)) {p q : ℝ}
    (hp : 0 < p) (hpq : p < q) (hq : q < 1)
    (hC : ∀ I : Finset (Fin r), prob μ {ω | I ⊆ C ω} ≤ p ^ #I) :
    prob μ {ω | q * r ≤ #(C ω)} ≤ Real.exp (-(r * kl q p)) := by
  have hs : 0 ≤ (q - p) / (p * (1 - q)) :=
    div_nonneg (by linarith) (mul_pos hp (by linarith)).le
  rw [← chernoff_eq hp hpq hq r]
  exact tail_le hμ C hs hC _

/-- **The case `q = 1`** (§4): `Pr[J ≥ r] ≤ p^r`. -/
theorem tail_all {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (C : Ω → Finset (Fin r)) {p : ℝ}
    (hC : ∀ I : Finset (Fin r), prob μ {ω | I ⊆ C ω} ≤ p ^ #I) :
    prob μ {ω | (r : ℝ) ≤ #(C ω)} ≤ p ^ r := by
  refine (prob_mono hμ fun ω hω => ?_).trans ((hC univ).trans_eq (by simp))
  have h1 : r ≤ #(C ω) := by exact_mod_cast hω
  have h2 : #(C ω) ≤ #(univ : Finset (Fin r)) := card_le_univ _
  simp only [card_univ, Fintype.card_fin] at h2
  have : C ω = univ := eq_univ_of_card _ (by simp; omega)
  simp [this]

/-- The limit of the divergence at `q = 1`: `D(1‖p) = ln (1/p)`. -/
theorem kl_one (p : ℝ) : kl 1 p = Real.log (1 / p) := by
  simp [kl]

/-- `exp (-r ln (1/p)) = p^r`: at `q = 1` the Chernoff form is `tail_all`. -/
theorem exp_neg_mul_log_inv {p : ℝ} (hp : 0 < p) (r : ℕ) :
    Real.exp (-(r * Real.log (1 / p))) = p ^ r := by
  rw [one_div, Real.log_inv, mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log hp]

/-! Events. The events `E i` and the set `hits E ω = {i | ω ∈ E i}` of the events that occur;
`J = |hits E ω|` and `{ω | I ⊆ hits E ω} = ⋂_{i ∈ I} E i`. -/

omit [Fintype Ω] in
/-- The indices of the events that contain `ω`. -/
noncomputable def hits (E : Fin r → Set Ω) (ω : Ω) : Finset (Fin r) := by
  classical exact univ.filter fun i => ω ∈ E i

omit [Fintype Ω] in
theorem mem_hits {E : Fin r → Set Ω} {ω : Ω} {i : Fin r} : i ∈ hits E ω ↔ ω ∈ E i := by
  classical
  unfold hits
  simp

omit [Fintype Ω] in
theorem setOf_subset_hits (E : Fin r → Set Ω) (I : Finset (Fin r)) :
    {ω | I ⊆ hits E ω} = ⋂ i ∈ I, E i := by
  ext ω
  simp only [Set.mem_iInter]
  exact ⟨fun (h : I ⊆ hits E ω) i hi => mem_hits.1 (h hi), fun h i hi => mem_hits.2 (h i hi)⟩

/-- **The moment bound for events** (§4). -/
theorem moment_le_events {μ : Ω → ℝ} (E : Fin r → Set Ω) {p s : ℝ} (hs : 0 ≤ s)
    (hE : ∀ I : Finset (Fin r), prob μ (⋂ i ∈ I, E i) ≤ p ^ #I) :
    ∑ ω, μ ω * (1 + s) ^ #(hits E ω) ≤ (1 + p * s) ^ r :=
  moment_le (hits E) hs fun I => by rw [setOf_subset_hits]; exact hE I

/-- **The Chernoff form for events** (§4). -/
theorem tail_chernoff_events {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (E : Fin r → Set Ω) {p q : ℝ}
    (hp : 0 < p) (hpq : p < q) (hq : q < 1)
    (hE : ∀ I : Finset (Fin r), prob μ (⋂ i ∈ I, E i) ≤ p ^ #I) :
    prob μ {ω | q * r ≤ #(hits E ω)} ≤ Real.exp (-(r * kl q p)) :=
  tail_chernoff hμ (hits E) hp hpq hq fun I => by rw [setOf_subset_hits]; exact hE I

end Moment

/-! ## Part C. Advice, approximation and the combined bound (§4) -/

section Advice

variable {Ω : Type*} [Fintype Ω]

/-- **Union over the advice** (§4): if for every advice value `α` the event `Bad α` has
probability at most `η`, the event that the advice actually given, `A ω`, is bad has
probability at most `|α| η`. -/
theorem prob_advice_le {α : Type*} [Fintype α] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (A : Ω → α)
    (Bad : α → Set Ω) {η : ℝ} (h : ∀ a, prob μ (Bad a) ≤ η) :
    prob μ {ω | ω ∈ Bad (A ω)} ≤ Fintype.card α * η := by
  calc prob μ {ω | ω ∈ Bad (A ω)} ≤ prob μ (⋃ a ∈ (univ : Finset α), Bad a) :=
        prob_mono hμ fun ω hω => Set.mem_biUnion (mem_univ (A ω)) hω
    _ ≤ ∑ a ∈ (univ : Finset α), prob μ (Bad a) := prob_biUnion_le hμ _ _
    _ ≤ ∑ _a ∈ (univ : Finset α), η := sum_le_sum fun a _ => h a
    _ = Fintype.card α * η := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- **Union over `a` bits of advice**: the factor is `2^a`. -/
theorem prob_advice_bits_le {a : ℕ} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (A : Ω → Fin a → Bool)
    (Bad : (Fin a → Bool) → Set Ω) {η : ℝ} (h : ∀ α, prob μ (Bad α) ≤ η) :
    prob μ {ω | ω ∈ Bad (A ω)} ≤ 2 ^ a * η := by
  have := prob_advice_le hμ A Bad h
  simpa using this

/-- **Averaging over the approximation** (§4). `G` is the bad event of the true decoder, `F ρ`
that of the approximator with coins `ρ`. If on every input of `G` the approximator is bad with
probability at least `c` over its coins, and every fixed approximator is bad with probability
at most `η`, then `c Pr[G] ≤ η`. -/
theorem mul_prob_le_of_approx {R : Type*} [Fintype R] {μ : Ω → ℝ} {ν : R → ℝ}
    (hμ : ∀ ω, 0 ≤ μ ω) (hν : IsProb ν) (G : Set Ω) (F : R → Set Ω) {c η : ℝ}
    (hc : ∀ ω ∈ G, c ≤ prob ν {ρ | ω ∈ F ρ}) (hF : ∀ ρ, prob μ (F ρ) ≤ η) :
    c * prob μ G ≤ η := by
  classical
  calc c * prob μ G = ∑ ω, G.indicator μ ω * c := by rw [prob, mul_comm, sum_mul]
    _ ≤ ∑ ω, μ ω * prob ν {ρ | ω ∈ F ρ} := by
        refine sum_le_sum fun ω _ => ?_
        by_cases h : ω ∈ G
        · rw [Set.indicator_of_mem h]
          exact mul_le_mul_of_nonneg_left (hc ω h) (hμ ω)
        · rw [Set.indicator_of_notMem h, zero_mul]
          exact mul_nonneg (hμ ω) (prob_nonneg hν.nonneg _)
    _ = ∑ ρ, ν ρ * prob μ (F ρ) := by
        simp only [prob, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun ρ _ => sum_congr rfl fun ω _ => ?_
        by_cases h : ω ∈ F ρ
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem (by exact h)]; ring
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (by exact h)]; ring
    _ ≤ ∑ ρ, ν ρ * η := sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left (hF ρ) (hν.nonneg ρ)
    _ = η := by rw [← sum_mul, hν.sum_eq_one, one_mul]

/-- **Pointwise approximation** (§4): if on every input the approximator agrees with the true
decoder with probability at least `99/100`, agreement carries the bad event of the decoder to
that of the approximator, and every fixed approximator is bad with probability at most `η`, then
the true decoder is bad with probability at most `(100/99) η`. -/
theorem prob_le_of_approx {R : Type*} [Fintype R] {μ : Ω → ℝ} {ν : R → ℝ}
    (hμ : ∀ ω, 0 ≤ μ ω) (hν : IsProb ν) (G : Set Ω) (F : R → Set Ω) (Agree : Ω → Set R)
    {η : ℝ} (hagree : ∀ ω, 99 / 100 ≤ prob ν (Agree ω))
    (hsub : ∀ ω ∈ G, ∀ ρ ∈ Agree ω, ω ∈ F ρ) (hF : ∀ ρ, prob μ (F ρ) ≤ η) :
    prob μ G ≤ 100 / 99 * η := by
  have h := mul_prob_le_of_approx hμ hν G F (c := 99 / 100)
    (fun ω hω => (hagree ω).trans (prob_mono hν.nonneg fun ρ hρ => hsub ω hω ρ hρ)) hF
  linarith

/-- The average over a further finite probability space (the masks) of bounds `≤ β`. -/
theorem prob_prod_le {M : Type*} [Fintype M] {κ : M → ℝ} {μ : Ω → ℝ} (hκ : IsProb κ)
    (E : M → Set Ω) {β : ℝ} (h : ∀ m, prob μ (E m) ≤ β) :
    prob (fun z : M × Ω => κ z.1 * μ z.2) {z | z.2 ∈ E z.1} ≤ β := by
  classical
  have hsplit : prob (fun z : M × Ω => κ z.1 * μ z.2) {z | z.2 ∈ E z.1} =
      ∑ m, κ m * prob μ (E m) := by
    rw [prob, Fintype.sum_prod_type]
    refine sum_congr rfl fun m _ => ?_
    rw [prob, mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    by_cases hω : ω ∈ E m
    · rw [Set.indicator_of_mem (show (m, ω) ∈ {z : M × Ω | z.2 ∈ E z.1} from hω),
        Set.indicator_of_mem hω]
    · rw [Set.indicator_of_notMem (show (m, ω) ∉ {z : M × Ω | z.2 ∈ E z.1} from hω),
        Set.indicator_of_notMem hω, mul_zero]
  rw [hsplit]
  calc ∑ m, κ m * prob μ (E m) ≤ ∑ m, κ m * β :=
        sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (h m) (hκ.nonneg m)
    _ = β := by rw [← sum_mul, hκ.sum_eq_one, one_mul]

/-- The product of two probability spaces. -/
theorem isProb_prod {M : Type*} [Fintype M] {κ : M → ℝ} {μ : Ω → ℝ} (hκ : IsProb κ)
    (hμ : IsProb μ) : IsProb (fun z : M × Ω => κ z.1 * μ z.2) where
  nonneg z := mul_nonneg (hκ.nonneg z.1) (hμ.nonneg z.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp [← mul_sum, hμ.sum_eq_one, hκ.sum_eq_one]

/-- **The combined bound** (§4), abstract form. Masks `m ∈ M` (weights `κ`), planted bits
`x ∈ X` (weights `μ`) and the coins `ρ ∈ R` of the approximation (weights `ν`) form finite
probability spaces. `A m x` is the advice (`a` bits), `T m α x` the set of the centres that the
true decoder with advice `α` gets right, and `C m α ρ x` the set of the blocks where the fixed
polynomial `Q_i` built from the coins `ρ` equals `f_i`. Hypotheses: on every input, with
probability at least `99/100` over the coins, `T ⊆ C` (all gates are right); and the direct
product bound of §2, `Pr_x[I ⊆ C] ≤ p^{|I|}`, for every fixed `m`, `α`, `ρ`. Then
`Pr_{m,x}[the decoder gets at least q r centres right] ≤ min {1, (100/99) 2^a e^{-r D(q‖p)}}`.
-/
theorem combined_bound {M X R : Type*} [Fintype M] [Fintype X] [Fintype R] {r a : ℕ}
    {κ : M → ℝ} {μ : X → ℝ} {ν : R → ℝ} (hκ : IsProb κ) (hμ : IsProb μ) (hν : IsProb ν)
    (A : M → X → Fin a → Bool) (T : M → (Fin a → Bool) → X → Finset (Fin r))
    (C : M → (Fin a → Bool) → R → X → Finset (Fin r)) {p q : ℝ}
    (hp : 0 < p) (hpq : p < q) (hq : q < 1)
    (hagree : ∀ m α x, 99 / 100 ≤ prob ν {ρ | T m α x ⊆ C m α ρ x})
    (hdp : ∀ m α ρ (I : Finset (Fin r)), prob μ {x | I ⊆ C m α ρ x} ≤ p ^ #I) :
    prob (fun z : M × X => κ z.1 * μ z.2) {z | q * r ≤ #(T z.1 (A z.1 z.2) z.2)} ≤
      min 1 (100 / 99 * 2 ^ a * Real.exp (-(r * kl q p))) := by
  refine le_min (prob_le_one (isProb_prod hκ hμ) _) ?_
  refine prob_prod_le hκ (fun m => {x | x ∈ {x | q * r ≤ #(T m (A m x) x)}}) fun m => ?_
  have hα : ∀ α, prob μ {x | q * r ≤ #(T m α x)} ≤ 100 / 99 * Real.exp (-(r * kl q p)) := by
    intro α
    refine prob_le_of_approx hμ.nonneg hν {x | q * r ≤ #(T m α x)}
      (fun ρ => {x | q * r ≤ #(C m α ρ x)}) (fun x => {ρ | T m α x ⊆ C m α ρ x})
      (hagree m α) (fun x hx ρ hρ => ?_) fun ρ => ?_
    · have hx' : q * r ≤ #(T m α x) := hx
      show q * r ≤ #(C m α ρ x)
      exact hx'.trans (by exact_mod_cast card_le_card hρ)
    · exact tail_chernoff hμ.nonneg (C m α ρ) hp hpq hq (hdp m α ρ)
  have := prob_advice_bits_le hμ.nonneg (A m) (fun α => {x | q * r ≤ #(T m α x)}) hα
  calc _ ≤ 2 ^ a * (100 / 99 * Real.exp (-(r * kl q p))) := this
    _ = 100 / 99 * 2 ^ a * Real.exp (-(r * kl q p)) := by ring

/-- **The advice lower bound** (§4): if the decoder succeeds with probability at least
`τ > 0`, then `a ln 2 ≥ r D(q‖p) + ln τ - ln (100/99)`. -/
theorem advice_lower_bound {a r : ℕ} {τ D : ℝ} (hτ : 0 < τ)
    (h : τ ≤ 100 / 99 * 2 ^ a * Real.exp (-(r * D))) :
    r * D + Real.log τ - Real.log (100 / 99) ≤ a * Real.log 2 := by
  have h2 : (0 : ℝ) < 2 ^ a := by positivity
  have hlog := Real.log_le_log hτ h
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) h2.ne',
    Real.log_exp, Real.log_pow] at hlog
  linarith

end Advice

/-! ## Part D. Functions of low degree on the cube and decision trees (§4) -/

section Cube

variable {K : Type*} [CommRing K] {n : ℕ}

/-- The coordinate `x_j ∈ {0, 1} ⊆ K` of a point `x` of the cube. -/
def bit (x : Fin n → Bool) (j : Fin n) : K := if x j then 1 else 0

/-- The monomial `x_T = ∏_{j ∈ T} x_j`, as a function on the cube. -/
def mono (T : Finset (Fin n)) : (Fin n → Bool) → K := fun x => ∏ j ∈ T, bit x j

variable (K n) in
/-- The functions of degree at most `L` on the cube: the span of the monomials `x_T` with
`|T| ≤ L`. -/
def lowDeg (L : ℕ) : Submodule K ((Fin n → Bool) → K) :=
  Submodule.span K (mono '' {T | #T ≤ L})

/-- `x_T` is `1` if all coordinates of `T` are `1`, and `0` otherwise. -/
theorem mono_apply (T : Finset (Fin n)) (x : Fin n → Bool) :
    (mono T x : K) = if ∀ j ∈ T, x j = true then 1 else 0 := by
  simp only [mono, bit]
  convert prod_boole (M₀ := K) (s := T) (p := fun j => x j = true)

/-- On the cube, `x_S x_T = x_{S ∪ T}`. -/
theorem mono_union (S T : Finset (Fin n)) :
    (mono (S ∪ T) : (Fin n → Bool) → K) = mono S * mono T := by
  funext x
  simp only [Pi.mul_apply, mono_apply, ite_zero_mul_ite_zero, mul_one, forall_mem_union]

/-- A monomial `x_T` has degree at most `|T|`. -/
theorem mono_mem_lowDeg {L : ℕ} {T : Finset (Fin n)} (h : #T ≤ L) :
    (mono T : (Fin n → Bool) → K) ∈ lowDeg K n L :=
  Submodule.subset_span ⟨T, h, rfl⟩

/-- The spaces of low degree increase with the degree. -/
theorem lowDeg_mono {L L' : ℕ} (h : L ≤ L') : lowDeg K n L ≤ lowDeg K n L' :=
  Submodule.span_mono (Set.image_mono fun _ hT => le_trans hT h)

/-- **Degrees add under products.** -/
theorem mul_mem_lowDeg {d e : ℕ} {f g : (Fin n → Bool) → K} (hf : f ∈ lowDeg K n d)
    (hg : g ∈ lowDeg K n e) : f * g ∈ lowDeg K n (d + e) := by
  have hle : lowDeg K n d * lowDeg K n e ≤ lowDeg K n (d + e) := by
    rw [lowDeg, lowDeg, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨S, hS, rfl⟩, _, ⟨T, hT, rfl⟩, rfl⟩
    show mono S * mono T ∈ _
    rw [← mono_union]
    exact mono_mem_lowDeg ((card_union_le S T).trans (add_le_add hS hT))
  exact hle (Submodule.mul_mem_mul hf hg)

/-- Constants have degree `0`. -/
theorem const_mem_lowDeg (L : ℕ) (c : K) :
    (fun _ => c : (Fin n → Bool) → K) ∈ lowDeg K n L := by
  have h : (fun _ => c : (Fin n → Bool) → K) = c • mono ∅ := by
    funext x
    simp [mono]
  rw [h]
  exact Submodule.smul_mem _ c (mono_mem_lowDeg (by simp))

/-- A coordinate `x_j` has degree at most `1`. -/
theorem bit_mem_lowDeg (j : Fin n) : (fun x => bit x j : (Fin n → Bool) → K) ∈ lowDeg K n 1 := by
  have h : (fun x => bit x j : (Fin n → Bool) → K) = mono {j} := by
    funext x
    simp [mono]
  rw [h]
  exact mono_mem_lowDeg (by simp)

/-- **Interpolation** (§4): `(1 - x_j) P₀ + x_j P₁` raises the degree by at most one. -/
theorem ite_mem_lowDeg {L : ℕ} (j : Fin n) {f₀ f₁ : (Fin n → Bool) → K}
    (h₀ : f₀ ∈ lowDeg K n L) (h₁ : f₁ ∈ lowDeg K n L) :
    (fun x => if x j then f₁ x else f₀ x) ∈ lowDeg K n (L + 1) := by
  have h : (fun x => if x j then f₁ x else f₀ x) =
      f₀ + (fun x => bit x j : (Fin n → Bool) → K) * (f₁ - f₀) := by
    funext x
    cases hx : x j <;> simp [bit, hx]
  rw [h]
  refine Submodule.add_mem _ (lowDeg_mono (Nat.le_succ L) h₀) ?_
  rw [add_comm]
  exact mul_mem_lowDeg (bit_mem_lowDeg j) (Submodule.sub_mem _ h₁ h₀)

/-- A function that reads at most one coordinate has degree at most one. -/
theorem mem_lowDeg_one {f : (Fin n → Bool) → K} (j : Fin n) (h : Bool → K)
    (hf : ∀ x, f x = h (x j)) : f ∈ lowDeg K n 1 := by
  have e : f = fun x => if x j then (fun _ => h true) x else (fun _ => h false) x := by
    funext x
    rw [hf]
    cases x j <;> rfl
  rw [e]
  exact ite_mem_lowDeg j (const_mem_lowDeg 0 _) (const_mem_lowDeg 0 _)

/-- The inputs of the circuit (§4): a local result of degree at most `L`, or a public bit or an
advice bit (degree at most `1`), has degree at most `max(1, L)`. -/
theorem mem_lowDeg_max_one {L : ℕ} {f : (Fin n → Bool) → K}
    (hf : f ∈ lowDeg K n L ∨ f ∈ lowDeg K n 1) : f ∈ lowDeg K n (max 1 L) :=
  hf.elim (lowDeg_mono (le_max_right 1 L) ·) (lowDeg_mono (le_max_left 1 L) ·)

/-- **Explicit form of the degree bound**: `f` has degree at most `L` iff
`f = ∑_T c_T x_T` with `c_T = 0` whenever `|T| > L`. -/
theorem mem_lowDeg_iff {L : ℕ} {f : (Fin n → Bool) → K} :
    f ∈ lowDeg K n L ↔
      ∃ c : Finset (Fin n) → K, (∀ T, L < #T → c T = 0) ∧ f = ∑ T, c T • mono T := by
  classical
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨T, hT, rfl⟩ := hg
      refine ⟨fun T' => if T' = T then 1 else 0, fun T' hT' => ?_, ?_⟩
      · have : T' ≠ T := by rintro rfl; exact absurd hT (not_le.2 hT')
        simp [this]
      · simp
    | zero => exact ⟨0, fun _ _ => rfl, by simp⟩
    | add g g' _ _ ihg ihg' =>
      obtain ⟨c, hc, rfl⟩ := ihg
      obtain ⟨c', hc', rfl⟩ := ihg'
      refine ⟨c + c', fun T hT => by simp [hc T hT, hc' T hT], ?_⟩
      simp [add_smul, sum_add_distrib]
    | smul a g _ ihg =>
      obtain ⟨c, hc, rfl⟩ := ihg
      refine ⟨a • c, fun T hT => by simp [hc T hT], ?_⟩
      simp [smul_sum, smul_smul]
  · rintro ⟨c, hc, rfl⟩
    refine Submodule.sum_mem _ fun T _ => ?_
    by_cases hT : #T ≤ L
    · exact Submodule.smul_mem _ _ (mono_mem_lowDeg hT)
    · rw [hc T (not_le.1 hT), zero_smul]
      exact Submodule.zero_mem _

/-- Sums keep the degree. -/
theorem sum_mem_lowDeg {ι : Type*} (s : Finset ι) {L : ℕ} (g : ι → (Fin n → Bool) → K)
    (hg : ∀ i ∈ s, g i ∈ lowDeg K n L) :
    (fun x => ∑ i ∈ s, g i x) ∈ lowDeg K n L := by
  rw [← sum_fn]
  exact Submodule.sum_mem _ hg

/-- A product of `|s|` factors of degree at most `D` has degree at most `|s| D`. -/
theorem prod_mem_lowDeg {ι : Type*} (s : Finset ι) {D : ℕ} (g : ι → (Fin n → Bool) → K)
    (hg : ∀ i ∈ s, g i ∈ lowDeg K n D) :
    (fun x => ∏ i ∈ s, g i x) ∈ lowDeg K n (#s * D) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const_mem_lowDeg (K := K) (n := n) 0 1
  | insert i s hi ih =>
    have e : (fun x => ∏ j ∈ insert i s, g j x) = g i * fun x => ∏ j ∈ s, g j x := by
      funext x
      simp [prod_insert hi]
    rw [e, card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact mul_mem_lowDeg (hg i (mem_insert_self i s))
      (ih fun j hj => hg j (mem_insert_of_mem hj))

end Cube

/-- Binary decision trees over `x : Fin n → Bool` with leaves in `K`: `node j t₀ t₁` queries
`x_j` and continues with `t₀` or `t₁`. -/
inductive DTree (n : ℕ) (K : Type*) where
  | leaf : K → DTree n K
  | node : Fin n → DTree n K → DTree n K → DTree n K

namespace DTree

variable {n : ℕ} {K : Type*}

/-- The function computed by a tree. -/
def eval : DTree n K → (Fin n → Bool) → K
  | leaf c, _ => c
  | node j t₀ t₁, x => if x j then t₁.eval x else t₀.eval x

/-- The depth: the largest number of queries along a path. -/
def depth : DTree n K → ℕ
  | leaf _ => 0
  | node _ t₀ t₁ => max t₀.depth t₁.depth + 1

/-- The number of leaves (it plays no role in the degree bound). -/
def size : DTree n K → ℕ
  | leaf _ => 1
  | node _ t₀ t₁ => t₀.size + t₁.size

variable [CommRing K]

/-- **A decision tree of depth `L` computes a polynomial of degree at most `L`** (§4). -/
theorem eval_mem_lowDeg (t : DTree n K) : t.eval ∈ lowDeg K n t.depth := by
  induction t with
  | leaf c => exact const_mem_lowDeg 0 c
  | node j t₀ t₁ ih₀ ih₁ =>
    exact ite_mem_lowDeg j (lowDeg_mono (le_max_left _ _) ih₀)
      (lowDeg_mono (le_max_right _ _) ih₁)

/-- **The decision tree bound** (§4), explicit form: a tree of depth at most `L`, of any size,
computes on the cube `∑_T c_T x_T` with `c_T = 0` for `|T| > L`. -/
theorem exists_poly {L : ℕ} (t : DTree n K) (hL : t.depth ≤ L) :
    ∃ c : Finset (Fin n) → K, (∀ T, L < #T → c T = 0) ∧
      ∀ x, t.eval x = ∑ T, c T * mono T x := by
  obtain ⟨c, hc, he⟩ := mem_lowDeg_iff.1 (lowDeg_mono hL t.eval_mem_lowDeg)
  exact ⟨c, hc, fun x => by rw [he]; simp⟩

end DTree

/-- Adaptive query trees over an arbitrary alphabet `A`: `query q c` asks the symbol `q` and
continues with `c a` on the answer `a`. -/
inductive QTree (Q A K : Type*) where
  | leaf : K → QTree Q A K
  | query : Q → (A → QTree Q A K) → QTree Q A K

namespace QTree

variable {Q A K : Type*} {n : ℕ}

/-- The function computed by a query tree when the symbol `q` reads `ans q x`. -/
def eval (ans : Q → (Fin n → Bool) → A) : QTree Q A K → (Fin n → Bool) → K
  | leaf c, _ => c
  | query q c, x => (c (ans q x)).eval ans x

/-- `DepthLE t L`: every path of `t` asks at most `L` queries. -/
inductive DepthLE : QTree Q A K → ℕ → Prop
  | leaf (c : K) (L : ℕ) : DepthLE (leaf c) L
  | query (q : Q) (c : A → QTree Q A K) (L : ℕ) : (∀ a, DepthLE (c a) L) →
      DepthLE (query q c) (L + 1)

/-- **Adaptive local reads** (§4): if every query reveals at most one planted bit (its answer is
a function of a single coordinate `x_j`, or constant), a query tree of depth at most `L`
computes a polynomial of degree at most `L`, whatever its size and alphabet. -/
theorem eval_mem_lowDeg [CommRing K] (ans : Q → (Fin n → Bool) → A)
    (hans : ∀ q, ∃ j : Fin n, ∃ h : Bool → A, ∀ x, ans q x = h (x j)) {t : QTree Q A K}
    {L : ℕ} (ht : DepthLE t L) : t.eval ans ∈ lowDeg K n L := by
  induction ht with
  | leaf c L => exact const_mem_lowDeg L c
  | query q c L _ ih =>
    obtain ⟨j, h, hj⟩ := hans q
    have e : (query q c).eval ans =
        fun x => if x j then (c (h true)).eval ans x else (c (h false)).eval ans x := by
      funext x
      simp only [eval, hj]
      cases x j <;> rfl
    rw [e]
    exact ite_mem_lowDeg j (ih _) (ih _)

end QTree

/-! ## Part E. The Razborov–Smolensky approximation of `OR` (§4) -/

section RS

variable {m k : ℕ}

/-- `OR(v) = 1 - ∏_i (1 - v_i)` over `F₂`. -/
def orBit (v : Fin m → ZMod 2) : ZMod 2 := 1 - ∏ i, (1 - v i)

/-- The approximation of `OR` from `k` subsets: `1 - ∏_t (1 - ∑_{i ∈ S_t} v_i)`. -/
def orApprox (S : Fin k → Finset (Fin m)) (v : Fin m → ZMod 2) : ZMod 2 :=
  1 - ∏ t, (1 - ∑ i ∈ S t, v i)

/-- A bit of `F₂` is `0` or `1`. -/
theorem zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

/-- In `F₂`, `1 - a ≠ 0` iff `a = 0`. -/
theorem one_sub_ne_zero_iff (a : ZMod 2) : 1 - a ≠ 0 ↔ a = 0 := by
  revert a; decide

/-- `OR(v)` is `0` on `v = 0` and `1` otherwise. -/
theorem orBit_eq (v : Fin m → ZMod 2) : orBit v = if v = 0 then 0 else 1 := by
  classical
  by_cases hv : v = 0
  · simp [orBit, hv]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    have hi1 : v i = 1 := (zmod_two_cases (v i)).resolve_left hi
    rw [ite_eq_right hv, orBit, prod_eq_zero (mem_univ i) (by rw [hi1]; rfl), sub_zero]

/-- Toggling `i₀` in a subset. -/
def toggle (i₀ : Fin m) (T : Finset (Fin m)) : Finset (Fin m) :=
  if i₀ ∈ T then T.erase i₀ else insert i₀ T

/-- Toggling is an involution. -/
theorem toggle_toggle (i₀ : Fin m) (T : Finset (Fin m)) : toggle i₀ (toggle i₀ T) = T := by
  unfold toggle
  by_cases h : i₀ ∈ T
  · simp [h, insert_erase h]
  · simp [h, erase_insert h]

/-- Toggling `i₀` adds `v_{i₀}` to the parity. -/
theorem sum_toggle (v : Fin m → ZMod 2) (i₀ : Fin m) (T : Finset (Fin m)) :
    ∑ i ∈ toggle i₀ T, v i = ∑ i ∈ T, v i + v i₀ := by
  unfold toggle
  by_cases h : i₀ ∈ T
  · rw [ite_eq_left h, sum_erase_eq_sub h, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
  · rw [ite_eq_right h, sum_insert h, add_comm]

/-- **Exactly half of the subsets have odd parity** on a nonzero `v`:
`2 #{S | ∑_{i ∈ S} v_i = 0} = 2^m`. -/
theorem two_mul_card_even (v : Fin m → ZMod 2) (hv : v ≠ 0) :
    2 * #(univ.filter fun T : Finset (Fin m) => ∑ i ∈ T, v i = 0) = 2 ^ m := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hv
  have h1 : v i₀ = 1 := (zmod_two_cases _).resolve_left hi₀
  have hodd : ∀ a : ZMod 2, a ≠ 0 ↔ a = 1 := fun a => by
    rcases zmod_two_cases a with rfl | rfl <;> decide
  have heq : #(univ.filter fun T : Finset (Fin m) => ∑ i ∈ T, v i = 0) =
      #(univ.filter fun T : Finset (Fin m) => ¬ ∑ i ∈ T, v i = 0) := by
    refine card_nbij' (toggle i₀) (toggle i₀) ?_ ?_ ?_ ?_
    · intro T hT
      have hT' : ∑ i ∈ T, v i = 0 := by simpa using hT
      have : ¬ ∑ i ∈ toggle i₀ T, v i = 0 := by rw [sum_toggle, hT', h1]; decide
      simpa using this
    · intro T hT
      have hT' : ∑ i ∈ T, v i = 1 := (hodd _).1 (by simpa using hT)
      have : ∑ i ∈ toggle i₀ T, v i = 0 := by rw [sum_toggle, hT', h1]; rfl
      simpa using this
    · intro T _; exact toggle_toggle i₀ T
    · intro T _; exact toggle_toggle i₀ T
  have htot := card_filter_add_card_filter_not (s := (univ : Finset (Finset (Fin m))))
    (fun T : Finset (Fin m) => ∑ i ∈ T, v i = 0)
  rw [card_univ, Fintype.card_finset, Fintype.card_fin] at htot
  omega

/-- The approximation is exact on `v = 0`. -/
theorem orApprox_zero (S : Fin k → Finset (Fin m)) :
    orApprox S (0 : Fin m → ZMod 2) = orBit (0 : Fin m → ZMod 2) := by
  simp [orApprox, orBit]

/-- On `v ≠ 0` the approximation fails exactly when every `S_t` has even parity. -/
theorem orApprox_ne_iff {v : Fin m → ZMod 2} (hv : v ≠ 0) (S : Fin k → Finset (Fin m)) :
    orApprox S v ≠ orBit v ↔ ∀ t, ∑ i ∈ S t, v i = 0 := by
  rw [orBit_eq, ite_eq_right hv, orApprox, Ne, sub_eq_self, ← Ne, prod_ne_zero_iff]
  simp only [mem_univ, true_implies, one_sub_ne_zero_iff]

/-- **Error of the approximation** (§4): over `k` independent uniform subsets, the
approximation differs from `OR(v)` with probability exactly `2^{-k}` when `v ≠ 0`, and never
when `v = 0`: `2^k #{S | error} = (2^m)^k` or `0`. -/
theorem two_pow_mul_card_orApprox_ne (v : Fin m → ZMod 2) :
    2 ^ k * #(univ.filter fun S : Fin k → Finset (Fin m) => orApprox S v ≠ orBit v) =
      if v = 0 then 0 else (2 ^ m) ^ k := by
  classical
  by_cases hv : v = 0
  · subst hv
    simp [orApprox_zero]
  · rw [ite_eq_right hv]
    have hset : (univ.filter fun S : Fin k → Finset (Fin m) => orApprox S v ≠ orBit v) =
        Fintype.piFinset fun _ => univ.filter fun T : Finset (Fin m) => ∑ i ∈ T, v i = 0 := by
      ext S
      simp [orApprox_ne_iff hv]
    rw [hset, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, ← mul_pow,
      two_mul_card_even v hv]

/-- The same, bounded, for every `v`. -/
theorem two_pow_mul_card_orApprox_ne_le (v : Fin m → ZMod 2) :
    2 ^ k * #(univ.filter fun S : Fin k → Finset (Fin m) => orApprox S v ≠ orBit v) ≤
      (2 ^ m) ^ k := by
  rw [two_pow_mul_card_orApprox_ne]
  split_ifs <;> simp

/-- The choice of `k` (§4): `k = max(1, ⌈log₂(100 max(1, S))⌉)` gives `100 S ≤ 2^k`. -/
theorem hundred_mul_le_two_pow (S : ℕ) :
    100 * S ≤ 2 ^ max 1 (Nat.clog 2 (100 * max 1 S)) := by
  calc 100 * S ≤ 100 * max 1 S := Nat.mul_le_mul_left _ (le_max_right 1 S)
    _ ≤ 2 ^ Nat.clog 2 (100 * max 1 S) := Nat.le_pow_clog (by norm_num) _
    _ ≤ 2 ^ max 1 (Nat.clog 2 (100 * max 1 S)) :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)

/-- **Degree of the approximation**: if every input `v_i` is a function of degree at most `D`
on the cube, `orApprox S v` has degree at most `k D`. -/
theorem orApprox_mem_lowDeg {n D : ℕ} (S : Fin k → Finset (Fin m))
    (f : Fin m → (Fin n → Bool) → ZMod 2) (hf : ∀ i, f i ∈ lowDeg (ZMod 2) n D) :
    (fun x => orApprox S fun i => f i x) ∈ lowDeg (ZMod 2) n (k * D) := by
  have hfac : ∀ t ∈ (univ : Finset (Fin k)),
      (fun x => 1 - ∑ i ∈ S t, f i x) ∈ lowDeg (ZMod 2) n D := fun t _ =>
    Submodule.sub_mem _ (const_mem_lowDeg D 1) (sum_mem_lowDeg _ _ fun i _ => hf i)
  have hprod := prod_mem_lowDeg univ (fun t x => 1 - ∑ i ∈ S t, f i x) hfac
  rw [card_univ, Fintype.card_fin] at hprod
  exact Submodule.sub_mem _ (const_mem_lowDeg _ 1) hprod

end RS

/-! ## Part F. Circuits with `AND`, `OR`, `XOR`, `NOT` gates (§4) -/

/-- A gate reading wires among `Fin w`: `AND`, `OR`, `XOR` of a set of wires, or `NOT` of one
wire. -/
inductive Gate (w : ℕ) where
  | and : Finset (Fin w) → Gate w
  | or : Finset (Fin w) → Gate w
  | xor : Finset (Fin w) → Gate w
  | not : Fin w → Gate w

namespace Gate

variable {w k : ℕ}

/-- The exact value of a gate on the wire values `v`. -/
def eval : Gate w → (Fin w → ZMod 2) → ZMod 2
  | and A, v => ∏ i ∈ A, v i
  | or A, v => 1 - ∏ i ∈ A, (1 - v i)
  | xor A, v => ∑ i ∈ A, v i
  | not i, v => 1 - v i

/-- The restriction of `v` to the wires of `A` (zero elsewhere). -/
def restrict (A : Finset (Fin w)) (v : Fin w → ZMod 2) : Fin w → ZMod 2 :=
  fun i => if i ∈ A then v i else 0

/-- The approximate value of a gate from `k` subsets `S` of its wires: `OR` is replaced by
`orApprox`, `AND` by its dual, and `XOR`, `NOT` are kept exact. -/
def approx (S : Fin k → Finset (Fin w)) : Gate w → (Fin w → ZMod 2) → ZMod 2
  | and A, v => 1 - orApprox S (restrict A (1 - v))
  | or A, v => orApprox S (restrict A v)
  | xor A, v => ∑ i ∈ A, v i
  | not i, v => 1 - v i

/-- `∏_i (1 - (v|_A)_i) = ∏_{i ∈ A} (1 - v_i)`. -/
theorem prod_restrict (A : Finset (Fin w)) (v : Fin w → ZMod 2) :
    ∏ i, (1 - restrict A v i) = ∏ i ∈ A, (1 - v i) := by
  classical
  have : ∀ i, 1 - restrict A v i = if i ∈ A then 1 - v i else 1 := fun i => by
    unfold restrict; split_ifs <;> simp
  simp_rw [this]
  rw [prod_ite_mem, univ_inter]

/-- An `OR` gate computes `OR` of the restriction of its wires. -/
theorem eval_or (A : Finset (Fin w)) (v : Fin w → ZMod 2) :
    (or A).eval v = orBit (restrict A v) := by
  rw [eval, orBit, prod_restrict]

/-- An `AND` gate is the dual of an `OR` gate. -/
theorem eval_and (A : Finset (Fin w)) (v : Fin w → ZMod 2) :
    (and A).eval v = 1 - orBit (restrict A (1 - v)) := by
  rw [eval, orBit, prod_restrict]
  simp

/-- **The per-gate error** (§4): on fixed true inputs `v`, the approximate gate is wrong for at
most a `2^{-k}` fraction of the choices of `S`. -/
theorem two_pow_mul_card_approx_ne_le (G : Gate w) (v : Fin w → ZMod 2) :
    2 ^ k * #(univ.filter fun S : Fin k → Finset (Fin w) => G.approx S v ≠ G.eval v) ≤
      (2 ^ w) ^ k := by
  cases G with
  | and A =>
    have : ∀ S : Fin k → Finset (Fin w), (and A).approx S v ≠ (and A).eval v ↔
        orApprox S (restrict A (1 - v)) ≠ orBit (restrict A (1 - v)) := fun S => by
      rw [approx, eval_and, Ne, Ne, sub_right_inj]
    simp_rw [this]
    exact two_pow_mul_card_orApprox_ne_le _
  | or A =>
    simp_rw [approx, eval_or]
    exact two_pow_mul_card_orApprox_ne_le _
  | xor A => simp [approx, eval]
  | not i => simp [approx, eval]

/-- **Degree of an approximate gate**: if every wire is a function of degree at most `D` on the
cube, the approximate gate has degree at most `k D` (for `k ≥ 1`). -/
theorem approx_mem_lowDeg {n D : ℕ} (hk : 1 ≤ k) (G : Gate w) (S : Fin k → Finset (Fin w))
    (f : Fin w → (Fin n → Bool) → ZMod 2) (hf : ∀ i, f i ∈ lowDeg (ZMod 2) n D) :
    (fun x => G.approx S fun i => f i x) ∈ lowDeg (ZMod 2) n (k * D) := by
  have hD : lowDeg (ZMod 2) n D ≤ lowDeg (ZMod 2) n (k * D) :=
    lowDeg_mono (Nat.le_mul_of_pos_left D hk)
  have hres : ∀ (A : Finset (Fin w)) (g : Fin w → (Fin n → Bool) → ZMod 2),
      (∀ i, g i ∈ lowDeg (ZMod 2) n D) →
      ∀ i, (fun x => restrict A (fun j => g j x) i) ∈ lowDeg (ZMod 2) n D := by
    intro A g hg i
    by_cases hi : i ∈ A
    · simpa [restrict, hi] using hg i
    · simpa [restrict, hi] using const_mem_lowDeg (K := ZMod 2) (n := n) D 0
  cases G with
  | and A =>
    have h1 : ∀ i, (fun x => 1 - f i x) ∈ lowDeg (ZMod 2) n D := fun i =>
      Submodule.sub_mem _ (const_mem_lowDeg D 1) (hf i)
    have := orApprox_mem_lowDeg S _ (hres A _ h1)
    exact Submodule.sub_mem _ (const_mem_lowDeg _ 1) this
  | or A => exact orApprox_mem_lowDeg S _ (hres A f hf)
  | xor A => exact hD (sum_mem_lowDeg _ _ fun i _ => hf i)
  | not i => exact hD (Submodule.sub_mem _ (const_mem_lowDeg D 1) (hf i))

end Gate

/-- Layered circuits with `N` inputs, of depth `h`, with `w` wires: each layer adds `w'` gates
reading any of the wires already present (inputs and earlier gates), so outputs may be shared and
layers may be skipped. -/
inductive Circ (N : ℕ) : ℕ → ℕ → Type where
  | inputs : Circ N 0 N
  | layer {h w : ℕ} (w' : ℕ) : Circ N h w → (Fin w' → Gate w) → Circ N (h + 1) (w + w')

namespace Circ

variable {N : ℕ}

/-- The exact values of all wires. -/
def eval : {h w : ℕ} → Circ N h w → (Fin N → ZMod 2) → Fin w → ZMod 2
  | _, _, inputs, v => v
  | _, _, layer _ C G, v => Fin.append (C.eval v) fun j => (G j).eval (C.eval v)

/-- The size: the number of gates. -/
def size : {h w : ℕ} → Circ N h w → ℕ
  | _, _, inputs => 0
  | _, _, layer w' C _ => C.size + w'

/-- The coins of the approximation: `k` subsets of its input wires for every gate. -/
def Rand (k : ℕ) : {h w : ℕ} → Circ N h w → Type
  | _, _, inputs => Unit
  | _, _, @layer _ _ w w' C _ => Rand k C × (Fin w' → Fin k → Finset (Fin w))

/-- The coins form a finite type. -/
instance instFintypeRand (k : ℕ) : {h w : ℕ} → (C : Circ N h w) → Fintype (C.Rand k)
  | _, _, inputs => inferInstanceAs (Fintype Unit)
  | _, _, @layer _ _ w w' C _ =>
    letI := instFintypeRand k C
    inferInstanceAs (Fintype (C.Rand k × (Fin w' → Fin k → Finset (Fin w))))

/-- The coins form a nonempty type. -/
instance instNonemptyRand (k : ℕ) : {h w : ℕ} → (C : Circ N h w) → Nonempty (C.Rand k)
  | _, _, inputs => inferInstanceAs (Nonempty Unit)
  | _, _, @layer _ _ w w' C _ =>
    letI := instNonemptyRand k C
    inferInstanceAs (Nonempty (C.Rand k × (Fin w' → Fin k → Finset (Fin w))))

/-- The approximate values of all wires, for the coins `ρ`. -/
def approxEval (k : ℕ) : {h w : ℕ} → (C : Circ N h w) → C.Rand k → (Fin N → ZMod 2) →
    Fin w → ZMod 2
  | _, _, inputs, _, v => v
  | _, _, @layer _ _ w w' C G, ρ, v =>
    Fin.append (C.approxEval k (ρ : C.Rand k × (Fin w' → Fin k → Finset (Fin w))).1 v)
      fun j => (G j).approx ((ρ : C.Rand k × (Fin w' → Fin k → Finset (Fin w))).2 j)
        (C.approxEval k (ρ : C.Rand k × (Fin w' → Fin k → Finset (Fin w))).1 v)

/-- `Good k C ρ v`: every gate of `C`, fed with its true inputs on `v`, is approximated
exactly by its coins. -/
def Good (k : ℕ) : {h w : ℕ} → (C : Circ N h w) → C.Rand k → (Fin N → ZMod 2) → Prop
  | _, _, inputs, _, _ => True
  | _, _, @layer _ _ w w' C G, ρ, v =>
    C.Good k (ρ : C.Rand k × (Fin w' → Fin k → Finset (Fin w))).1 v ∧
      ∀ j, (G j).approx ((ρ : C.Rand k × (Fin w' → Fin k → Finset (Fin w))).2 j) (C.eval v) =
        (G j).eval (C.eval v)

/-- **Correct gates give the exact circuit** (§4). -/
theorem approxEval_eq_of_good (k : ℕ) {h w : ℕ} (C : Circ N h w) (ρ : C.Rand k)
    (v : Fin N → ZMod 2) (hρ : C.Good k ρ v) : C.approxEval k ρ v = C.eval v := by
  induction C with
  | inputs => rfl
  | layer w' C G ih =>
    obtain ⟨h₁, h₂⟩ := hρ
    simp only [approxEval, eval, ih ρ.1 h₁, h₂]

end Circ

section Count

/-- The marginal of a uniform function on one coordinate:
`#{f | P (f j)} |R| = #{r | P r} |ι → R|`. -/
theorem natCard_marginal {ι R : Type*} [DecidableEq ι] (j : ι) (P : R → Prop) :
    Nat.card {f : ι → R // P (f j)} * Nat.card R = Nat.card {r // P r} * Nat.card (ι → R) := by
  have e₁ : {f : ι → R // P (f j)} ≃ {r // P r} × ({i // i ≠ j} → R) :=
    (Equiv.subtypeEquiv (Equiv.piSplitAt j fun _ => R) fun _ => Iff.rfl).trans
      Equiv.prodSubtypeFstEquivSubtypeProd
  rw [Nat.card_congr e₁, Nat.card_congr (Equiv.piSplitAt j fun _ => R), Nat.card_prod,
    Nat.card_prod]
  ring

/-- The union bound for two predicates, in cardinalities. -/
theorem natCard_or_le {α : Type*} [Finite α] (P Q : α → Prop) :
    Nat.card {x // P x ∨ Q x} ≤ Nat.card {x // P x} + Nat.card {x // Q x} := by
  classical
  have := Fintype.ofFinite α
  simp only [Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_or P Q

/-- The union bound for a finite family of predicates, in cardinalities. -/
theorem natCard_exists_le {α ι : Type*} [Fintype α] [Fintype ι] (Q : ι → α → Prop) :
    Nat.card {x // ∃ j, Q j x} ≤ ∑ j, Nat.card {x // Q j x} := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc #(univ.filter fun x => ∃ j, Q j x) = #(univ.biUnion fun j => univ.filter (Q j)) := by
        congr 1; ext x; simp
    _ ≤ _ := card_biUnion_le

/-- A predicate on the first factor of a product. -/
theorem natCard_fst {α β : Type*} (P : α → Prop) :
    Nat.card {x : α × β // P x.1} = Nat.card {a // P a} * Nat.card β := by
  rw [Nat.card_congr Equiv.prodSubtypeFstEquivSubtypeProd, Nat.card_prod]

/-- A predicate on the second factor of a product. -/
theorem natCard_snd {α β : Type*} (Q : β → Prop) :
    Nat.card {x : α × β // Q x.2} = Nat.card α * Nat.card {b // Q b} := by
  have e : {x : α × β // Q x.2} ≃ {b // Q b} × α :=
    (Equiv.subtypeEquiv (Equiv.prodComm α β) fun _ => Iff.rfl).trans
      Equiv.prodSubtypeFstEquivSubtypeProd
  rw [Nat.card_congr e, Nat.card_prod, mul_comm]

/-- The per-gate error in cardinalities. -/
theorem Gate.two_pow_mul_natCard_le {w k : ℕ} (G : Gate w) (v : Fin w → ZMod 2) :
    2 ^ k * Nat.card {S : Fin k → Finset (Fin w) // G.approx S v ≠ G.eval v} ≤
      Nat.card (Fin k → Finset (Fin w)) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_finset, Fintype.card_fin, Fintype.card_fin]
  exact G.two_pow_mul_card_approx_ne_le v

/-- A layer of `w'` gates: the coins of some gate fail with probability at most `w' 2^{-k}`. -/
theorem two_pow_mul_natCard_layer_le {w w' k : ℕ} (G : Fin w' → Gate w) (v : Fin w → ZMod 2) :
    2 ^ k * Nat.card {σ : Fin w' → Fin k → Finset (Fin w) //
        ∃ j, (G j).approx (σ j) v ≠ (G j).eval v} ≤
      w' * Nat.card (Fin w' → Fin k → Finset (Fin w)) := by
  have hpos : 0 < Nat.card (Fin k → Finset (Fin w)) := Nat.card_pos
  have hj : ∀ j, 2 ^ k * Nat.card {σ : Fin w' → Fin k → Finset (Fin w) //
      (G j).approx (σ j) v ≠ (G j).eval v} ≤ Nat.card (Fin w' → Fin k → Finset (Fin w)) := by
    intro j
    have hm := natCard_marginal (R := Fin k → Finset (Fin w)) j
      (fun S => (G j).approx S v ≠ (G j).eval v)
    have hg := (G j).two_pow_mul_natCard_le (k := k) v
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc 2 ^ k * Nat.card {σ : Fin w' → Fin k → Finset (Fin w) //
          (G j).approx (σ j) v ≠ (G j).eval v} * Nat.card (Fin k → Finset (Fin w))
        = 2 ^ k * Nat.card {S : Fin k → Finset (Fin w) // (G j).approx S v ≠ (G j).eval v} *
          Nat.card (Fin w' → Fin k → Finset (Fin w)) := by rw [mul_assoc, hm, mul_assoc]
      _ ≤ Nat.card (Fin k → Finset (Fin w)) * Nat.card (Fin w' → Fin k → Finset (Fin w)) :=
          Nat.mul_le_mul_right _ hg
      _ = _ := mul_comm _ _
  calc 2 ^ k * Nat.card {σ : Fin w' → Fin k → Finset (Fin w) //
        ∃ j, (G j).approx (σ j) v ≠ (G j).eval v}
      ≤ 2 ^ k * ∑ j, Nat.card {σ : Fin w' → Fin k → Finset (Fin w) //
        (G j).approx (σ j) v ≠ (G j).eval v} :=
        Nat.mul_le_mul_left _ (natCard_exists_le _)
    _ = ∑ j, 2 ^ k * Nat.card {σ : Fin w' → Fin k → Finset (Fin w) //
        (G j).approx (σ j) v ≠ (G j).eval v} := mul_sum _ _ _
    _ ≤ ∑ _j : Fin w', Nat.card (Fin w' → Fin k → Finset (Fin w)) := sum_le_sum fun j _ => hj j
    _ = w' * Nat.card (Fin w' → Fin k → Finset (Fin w)) := by
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

end Count

namespace Circ

variable {N : ℕ}

/-- **The union bound over the gates** (§4): on every fixed input, the coins for which some
gate is wrong on its true inputs are at most a `S 2^{-k}` fraction, `S` the size. -/
theorem two_pow_mul_natCard_bad_le (k : ℕ) (v : Fin N → ZMod 2) {h w : ℕ} (C : Circ N h w) :
    2 ^ k * Nat.card {ρ : C.Rand k // ¬ C.Good k ρ v} ≤ C.size * Nat.card (C.Rand k) := by
  induction C with
  | inputs => simp [Good]
  | @layer h w w' C G ih =>
    have e : Nat.card {ρ : (layer w' C G).Rand k // ¬ (layer w' C G).Good k ρ v} =
        Nat.card {ρ : C.Rand k × (Fin w' → Fin k → Finset (Fin w)) //
          ¬ C.Good k ρ.1 v ∨ ∃ j, (G j).approx (ρ.2 j) (C.eval v) ≠ (G j).eval (C.eval v)} := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun ρ => ?_)
      simp only [Good, not_and_or, not_forall]
    have ecard : Nat.card ((layer w' C G).Rand k) =
        Nat.card (C.Rand k) * Nat.card (Fin w' → Fin k → Finset (Fin w)) :=
      Nat.card_prod _ _
    rw [e, ecard, size]
    have hor := natCard_or_le (α := C.Rand k × (Fin w' → Fin k → Finset (Fin w)))
      (fun ρ => ¬ C.Good k ρ.1 v)
      (fun ρ => ∃ j, (G j).approx (ρ.2 j) (C.eval v) ≠ (G j).eval (C.eval v))
    rw [natCard_fst (fun ρ => ¬ C.Good k ρ v),
      natCard_snd (fun σ : Fin w' → Fin k → Finset (Fin w) =>
        ∃ j, (G j).approx (σ j) (C.eval v) ≠ (G j).eval (C.eval v))] at hor
    have hl := two_pow_mul_natCard_layer_le (k := k) G (C.eval v)
    calc 2 ^ k * Nat.card {ρ : C.Rand k × (Fin w' → Fin k → Finset (Fin w)) //
          ¬ C.Good k ρ.1 v ∨ ∃ j, (G j).approx (ρ.2 j) (C.eval v) ≠ (G j).eval (C.eval v)}
        ≤ 2 ^ k * Nat.card {ρ // ¬ C.Good k ρ v} *
            Nat.card (Fin w' → Fin k → Finset (Fin w)) +
          Nat.card (C.Rand k) * (2 ^ k * Nat.card {σ : Fin w' → Fin k → Finset (Fin w) //
            ∃ j, (G j).approx (σ j) (C.eval v) ≠ (G j).eval (C.eval v)}) := by
          calc _ ≤ 2 ^ k * (Nat.card {ρ // ¬ C.Good k ρ v} *
                Nat.card (Fin w' → Fin k → Finset (Fin w)) +
              Nat.card (C.Rand k) * Nat.card {σ : Fin w' → Fin k → Finset (Fin w) //
                ∃ j, (G j).approx (σ j) (C.eval v) ≠ (G j).eval (C.eval v)}) :=
                Nat.mul_le_mul_left _ hor
            _ = _ := by ring
      _ ≤ C.size * Nat.card (C.Rand k) * Nat.card (Fin w' → Fin k → Finset (Fin w)) +
          Nat.card (C.Rand k) * (w' * Nat.card (Fin w' → Fin k → Finset (Fin w))) :=
          add_le_add (Nat.mul_le_mul_right _ ih) (Nat.mul_le_mul_left _ hl)
      _ = (C.size + w') * (Nat.card (C.Rand k) *
          Nat.card (Fin w' → Fin k → Finset (Fin w))) := by ring

/-- **All gates are right with probability at least `99/100`** (§4) when `100 S ≤ 2^k`. -/
theorem prob_good_ge (k : ℕ) (v : Fin N → ZMod 2) {h w : ℕ} (C : Circ N h w)
    (hk : 100 * C.size ≤ 2 ^ k) : 99 / 100 ≤ prob (unif (C.Rand k)) {ρ | C.Good k ρ v} := by
  have hsum := (isProb_unif (C.Rand k)).sum_eq_one
  have hc := prob_add_compl (unif (C.Rand k)) {ρ | C.Good k ρ v}
  rw [hsum] at hc
  have hbad : Nat.card ↥({ρ | C.Good k ρ v}ᶜ) = Nat.card {ρ : C.Rand k // ¬ C.Good k ρ v} := rfl
  have hcount := two_pow_mul_natCard_bad_le k v C
  have hpos : 0 < Nat.card (C.Rand k) := Nat.card_pos
  have h100 : 100 * Nat.card {ρ : C.Rand k // ¬ C.Good k ρ v} ≤ Nat.card (C.Rand k) := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos k)
    calc 2 ^ k * (100 * Nat.card {ρ : C.Rand k // ¬ C.Good k ρ v})
        = 100 * (2 ^ k * Nat.card {ρ : C.Rand k // ¬ C.Good k ρ v}) := by ring
      _ ≤ 100 * (C.size * Nat.card (C.Rand k)) := Nat.mul_le_mul_left _ hcount
      _ = 100 * C.size * Nat.card (C.Rand k) := by ring
      _ ≤ 2 ^ k * Nat.card (C.Rand k) := Nat.mul_le_mul_right _ hk
  have hprob : prob (unif (C.Rand k)) {ρ | C.Good k ρ v}ᶜ ≤ 1 / 100 := by
    rw [prob_unif, hbad, ← Nat.card_eq_fintype_card, div_le_iff₀ (by exact_mod_cast hpos)]
    have : (100 : ℝ) * Nat.card {ρ : C.Rand k // ¬ C.Good k ρ v} ≤ Nat.card (C.Rand k) := by
      exact_mod_cast h100
    linarith
  linarith

/-- **Degree after composition** (§4): if every circuit input is a function of degree at most
`d₀` on the cube and `k ≥ 1`, every wire of the approximate circuit of depth `h` has degree at
most `d₀ k^h`, whatever the coins. -/
theorem approxEval_mem_lowDeg {n d₀ k : ℕ} (hk : 1 ≤ k) (u : Fin N → (Fin n → Bool) → ZMod 2)
    (hu : ∀ i, u i ∈ lowDeg (ZMod 2) n d₀) {h w : ℕ} (C : Circ N h w) :
    ∀ (ρ : C.Rand k) (j : Fin w),
      (fun x => C.approxEval k ρ (fun i => u i x) j) ∈ lowDeg (ZMod 2) n (d₀ * k ^ h) := by
  induction C with
  | inputs =>
    intro ρ j
    rw [pow_zero, mul_one]
    exact hu j
  | @layer h w w' C G ih =>
    intro ρ j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [approxEval, Fin.append_left]
      exact lowDeg_mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (Nat.le_succ h)))
        (ih ρ.1 j)
    · simp only [approxEval, Fin.append_right]
      have := Gate.approx_mem_lowDeg hk (G j) (ρ.2 j)
        (fun i x => C.approxEval k ρ.1 (fun i => u i x) i) (ih ρ.1)
      have e : d₀ * k ^ (h + 1) = k * (d₀ * k ^ h) := by ring
      rw [e]
      exact this

/-- **The Razborov–Smolensky step** (§4). For a circuit of size `S` and depth `h` whose inputs
(local results of degree at most `L`, public bits of degree at most `1`, advice bits) have degree
at most `max(1, L)`, and `k = max(1, ⌈log₂(100 max(1, S))⌉)`: on every fixed input, with
probability at least `99/100` over the coins, the approximate circuit computes exactly the true
one, and for all coins every wire has degree at most `max(1, L) k^h`. -/
theorem razborov_smolensky {n L : ℕ} (u : Fin N → (Fin n → Bool) → ZMod 2)
    (hu : ∀ i, u i ∈ lowDeg (ZMod 2) n (max 1 L)) {h w : ℕ} (C : Circ N h w) :
    (∀ x : Fin n → Bool, 99 / 100 ≤
      prob (unif (C.Rand (max 1 (Nat.clog 2 (100 * max 1 C.size)))))
        {ρ | C.approxEval _ ρ (fun i => u i x) = C.eval (fun i => u i x)}) ∧
    ∀ ρ j, (fun x => C.approxEval (max 1 (Nat.clog 2 (100 * max 1 C.size))) ρ
        (fun i => u i x) j) ∈
      lowDeg (ZMod 2) n (max 1 L * max 1 (Nat.clog 2 (100 * max 1 C.size)) ^ h) := by
  refine ⟨fun x => ?_, approxEval_mem_lowDeg (le_max_left _ _) u hu C⟩
  refine (prob_good_ge _ (fun i => u i x) C (hundred_mul_le_two_pow C.size)).trans
    (prob_mono (isProb_unif _).nonneg fun ρ hρ => ?_)
  exact approxEval_eq_of_good _ C ρ _ hρ

end Circ

end PlantedReads
