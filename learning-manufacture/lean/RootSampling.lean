import PlantedReads
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.InformationTheory.Hamming

/-! # Root sampling: independent greedy roots, Markov and the transfer by double counting

Formalises the finite and deterministic parts of the note on robust transfer by independent
sampling of the roots. The roots `R = (R₁, …, R_r)` are drawn one after the other, each uniform
among the centres of `U` in conflict with no earlier root, the closed neighbourhoods of the
conflict graph having at most `L` elements. After `i - 1` roots at least `|U| - (i - 1) L`
centres remain, so for every fixed set `D`, conditionally on the history,
`Pr[R_i ∈ D] ≤ |D| / (|U| - (i - 1) L)`; summing over the steps,
`E|R ∩ D| ≤ r |D| / (|U| - r L)`, and Markov gives `Pr_R[J_R ≥ (1 - δ) r] ≥ 1 - β/δ` for
`J_R = r - |R ∩ D|`. Double counting over the pairs `(Z, R)`, with `R` independent of `Z`,
combines this with a direct-product tail valid for each fixed admissible `R`:
`(ρ - ε₀)(1 - β/δ) ≤ P`. With robust rigidity off an event of mass `e^{-cn}` this gives the
note's bound `ρ ≤ e^{-cn} + (100/99) 2^a e^{-r D(1-δ‖p)} / (1 - β/δ)`, `β = (2t/3)/(|U| - r L)`.
The consequences are proved in non-asymptotic form.

Setting.
- Sampler. Centres form a type `α` with decidable equality; `U` is a finite set of centres and
  `N x` the blocking set of `x`, with `|N x| ≤ L`; for a conflict relation `conf`, the note's
  blocking set is `closedNbhd U conf x = {v ∈ U | v = x ∨ conf x v}`. A history `h` is the list
  of the roots drawn so far, latest first; `avail U N h` is the set of the centres of `U` outside
  every `N x`, `x ∈ h`, and `Adm U N h` says that each root was available when it was drawn.
- Kernels. A step kernel `κ h x` is the probability of drawing `x` after the history `h`;
  `IsKernel U κ` says that it is nonnegative with mass at most one on `U`. `seqs U k` is the
  finite set of the histories of length `k` in `U` and `wt κ s` the weight of a history, the
  product of its step probabilities. `stepProb U κ D h = ∑_{x ∈ U ∩ D} κ h x` is the conditional
  probability that the next root lies in `D`, and `hitCount D s` the number of roots of `s` in
  `D`, the note's `|R ∩ D|`.
- The note's sampler is the kernel `greedy U N`, uniform on `avail U N h`. `Runs U r` is the
  finite sample space of the runs of `r` roots and `law U N r` their weights. Probabilities are
  those of `PlantedReads`: `prob μ E = ∑_{ω ∈ E} μ ω` and `IsProb μ` (nonnegative, mass one).
- Transfer. Hidden words are `z : V → G` with any weights `μ` (uniform in the note), the public
  map is any `F : (V → G) → W → Γ` (the host map `F_H`) and the output is any
  `w : (V → G) → V → G`, the note's `w = C(Y, A(Y))` with `Y = F_H(z)`; it does not receive `R`.
  `d` is `hammingDist`. `RigidAt F T z`: every `w'` with `d(F w', F z) ≤ T` has
  `3 d(w', z) ≤ 2 d(F w', F z)`. `wrong w z` is the set where `w` and `z` differ and
  `correct w z R` the number of roots where `w` is right, the note's `J_R`.
- Divergence and entropy. `kl q p = D(q‖p)` is `PlantedReads.kl`, in nats; `binEntropy` is
  Mathlib's binary entropy `h(δ) = -δ ln δ - (1 - δ) ln (1 - δ)`, so that `H₂ = h / ln 2`.

Main results
1. The sampler. `mem_avail`, `avail_nil`, `avail_cons`, `avail_subset`;
   **`card_avail_ge`**: after `k` roots at least `|U| - k L` centres are available.
   `closedNbhd`, `mem_avail_closedNbhd`, `adm_iff`, **`adm_closedNbhd_iff`** (the admissible
   histories are the lists of distinct, pairwise non-conflicting centres), `Adm.nodup`. Kernels:
   `mem_seqs`, `sum_seqs_succ`, `IsKernel.wt_nonneg`, `IsKernel.sum_wt_le_one`,
   `sum_wt_eq_one`, `sum_wt_cons` (`stepProb` is the conditional probability),
   `hitCount_cons`, `hitCount_eq_card`; **`expect_hitCount_le`** (abstract version): for any
   kernel whose step probabilities into `D` after `i` roots are at most `b i`,
   `E|R ∩ D| ≤ ∑_{i < r} b i`. The greedy sampler: `sum_greedy`, `isKernel_greedy`,
   `sum_greedy_eq_one`, `stepProb_greedy`, `cast_sub_pos`; **`stepProb_greedy_le`** (the step
   bound `|D| / (|U| - (i - 1) L)` given any history), `sum_wt_cons_le` (its joint form),
   `expect_greedy_le_sum`; **`expect_greedy_le`**: `E|R ∩ D| ≤ r |D| / (|U| - r L)` for
   `r L < |U|`; `sum_wt_greedy` (mass one), `adm_of_wt_ne_zero` (admissible support).
2. Markov. `law`, `isProb_law`, `law_support`, `expect_law`, `markov`;
   **`prob_hitCount_ge`**: `Pr_R[|R ∩ D| ≥ δ r] ≤ β/δ` with `β = |D| / (|U| - r L)`;
   **`prob_roots_good`**: `Pr_R[r - |R ∩ D| ≥ (1 - δ) r] ≥ 1 - β/δ`.
3. Double counting. `prob_prod_eq_left`, `prob_prod_eq_right`; **`double_counting`**:
   `c Pr[S] ≤ Pr_{Z,R}[E] ≤ P`; `mul_le_of_double_counting`: `(ρ - ε₀) c ≤ P`;
   **`le_add_div_of_double_counting`**: `ρ ≤ ε₀ + P / c` for `c > 0`.
4. Assembly. `RigidAt`, `wrong`, `card_wrong`, `correct`, `correct_add_hitCount`
   (`J_R = r - |R ∩ D|`), `prob_le_add`; **`transfer`**: `ρ ≤ ε₀ + P / (1 - β/δ)`;
   **`transfer_note`**: the note's theorem,
   `ρ ≤ e^{-cn} + (100/99) 2^a e^{-r D(1-δ‖p)} / (1 - β/δ)` for `β < δ < 1 - p`.
5. Consequences. `div_sqrt_add_le`, `le_sqrt_of_le_one`; **`sqrt_choice`**: with
   `δ = √β + r^{-1/2}`, `β < δ`, `β/δ ≤ √β` and `1 - β/δ ≥ 1 - √β > 0` for `β < 1`.
   `mul_log_div_sub`, `kl_sub_kl`, `mul_log_div_half`; **`kl_one_sub_half`**:
   `D(1 - δ‖1/2) = ln 2 - h(δ)`; **`kl_half_sub_le`**: `D(q‖p) ≥ D(q‖1/2) - (2p - 1)(2q - 1)`;
   **`kl_one_sub_ge`**: `D(1 - δ‖p) ≥ ln 2 - h(δ) - 2η` for `p ≤ 1/2 + η`;
   **`kl_le_kl_of_le`** (`D(q‖·)` decreases on `(0, q]`), `kl_one_sub_half_anti` (decreasing in
   `δ ∈ [0, 1/2]`), `tendsto_kl_one_sub_half` (`→ ln 2` as `δ → 0`). **`linear_factor`**:
   `1 - β/δ ≥ 1 - (2τ/3)/δ > 0` for `β ≤ 2τ/3 < δ`; `beta_le_of_linear`:
   `β ≤ (2τ/3)/(1 - ε)` for `t ≤ τ n`, `|U| - r L ≥ (1 - ε) n`. `floor_mul_le`, **`r_choice`**:
   `r = ⌊|U| / (L k)⌋` gives `r L < |U|` and `|U| - r L ≥ (1 - 1/k) |U|` for `k > 1`.
   **`advice_rate`**, **`advice_rate_half`**: `a ln 2 ≥ r (ln 2 - h(δ) - 2η) +
   ln ((ρ - ε₀)(1 - β/δ)) - ln (100/99)`; `bound_mono`.
6. The regimes. **`transfer_sqrt`** (`t = o(n)`): with `δ = √β + r^{-1/2} ≤ 1/2`,
   `ρ ≤ e^{-cn} + (100/99) 2^a e^{-r (ln 2 - h(δ) - 2η)} / (1 - √β)`; **`transfer_linear`**
   (`t ≤ τ n`): the same with the factor `1 - (2τ/3) / ((1 - ε) δ)`.

Comparison with the note
- The sampler is formalised in full, as an explicit law on the runs, defined by recursion on
  the history (latest root first) through its step kernel; the abstract version
  (`expect_hitCount_le`, any kernel with the step bound) is proved first and the greedy uniform
  sampler is an instance. The note's step `i` is a history of length `i - 1`. The expectation
  bound is proved by induction on `r`, which is the linearity of expectation over the steps
  combined with the conditional bound; the exact sum `∑_{i < r} |D| / (|U| - i L)` is sharper
  than `r |D| / (|U| - r L)`. Only `|N x| ≤ L` is used: any blocking sets work, closed
  neighbourhoods included. `|R ∩ D|` is counted along the run (`hitCount`); on the support the
  roots are distinct as soon as every centre blocks itself (`Adm.nodup`, `hitCount_eq_card`).
- Markov holds for every `δ > 0` (and `r > 0`); `β < δ` enters only in the division step.
  The bound `1 - β/δ` holds for every `β ≥ |D| / (|U| - r L)`, in particular for the note's
  `β = (2t/3)/(|U| - r L)` on the event where rigidity gives `|D| = d(w, z) ≤ 2t/3`.
- Double counting needs the direct-product bound only for the runs of positive weight, which
  are admissible lists of `r` roots (`law_support`); the lower bound needs no sign on `c`.
- In `transfer` and `transfer_note`, robust rigidity is the hypothesis `hrig` (the hidden words
  that are not `RigidAt F T` have mass at most `ε₀`, resp. `e^{-cn}`, with `t ≤ T`, the note's
  `t ≤ α m` for `T = ⌊α m⌋`) and the direct-product tail is the hypothesis `hdp`, for every
  admissible list of `r` roots and every `p < q < 1`; this is the shape of the conclusion of
  `PlantedReads.combined_bound`. The law of `z` is arbitrary, and so are `F` and `w`, provided
  `w` does not see `R`: the independence is the product law of `double_counting`.
- Consequences. The `o(·)` statements are replaced by explicit inequalities:
  `D(1 - δ‖p_n) = ln 2 - o(1)` becomes `kl_one_sub_ge` (with `p_n ≤ 1/2 + η`) and
  `tendsto_kl_one_sub_half`; `β_n/δ = o(1)` becomes `β/δ ≤ √β`; `β_n ≤ 2τ/3 + o(1)` becomes
  `β ≤ (2τ/3)/(1 - ε)`; `a ≥ (1 - H₂(δ) - o(1)) r` becomes `advice_rate_half`. The note's
  argument is correct as written; no statement had to be corrected.

Not formalised
- The host properties: robust rigidity and the mass `e^{-cn}` of its failure, the set `U` of
  `n - o(n)` centres with tree balls, the bound `L = polylog(n)` on the conflict
  neighbourhoods; they enter as the hypotheses `hrig`, `hN` and `hrL`.
- The direct-product tail for a fixed `R` (hypothesis `hdp`), in particular the transport by
  the gauge of §3.8 from the planted space of `PlantedReads.combined_bound` to the law of `z`.
- The asymptotics (`r = n / polylog(n)`, `r L = o(n)`, `t = o(n)`, `p_n = 1/2 + o(1)`,
  `ρ ≤ e^{-Ω_ε(r)}`, `a ≥ (1 - o(1)) r`), beyond the explicit inequalities above, and the
  optional Chernoff tail for the roots.

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only.
Robust rigidity, the direct-product tail and the size of the blocking sets are explicit
hypotheses of the theorems.
-/

namespace RootSampling

open Finset PlantedReads

/-! ## Part 1. The greedy sampler and the expectation bound -/

section Sampler

variable {α : Type*} [DecidableEq α]

/-- The centres of `U` still available after the history `h` (the roots drawn so far, latest
first): those outside the blocking set `N x` of every earlier root `x`. -/
def avail (U : Finset α) (N : α → Finset α) (h : List α) : Finset α :=
  U.filter fun v => ∀ x ∈ h, v ∉ N x

variable {U : Finset α} {N : α → Finset α}

/-- Membership in the available set. -/
theorem mem_avail {h : List α} {v : α} : v ∈ avail U N h ↔ v ∈ U ∧ ∀ x ∈ h, v ∉ N x := by
  simp [avail]

/-- Before the first root every centre of `U` is available. -/
theorem avail_nil : avail U N [] = U := by
  ext v; simp [avail]

/-- A new root `x` removes its blocking set `N x`. -/
theorem avail_cons (x : α) (h : List α) : avail U N (x :: h) = avail U N h \ N x := by
  ext v; simp only [mem_avail, mem_sdiff, List.mem_cons, forall_eq_or_imp]; tauto

/-- Available centres lie in `U`. -/
theorem avail_subset (h : List α) : avail U N h ⊆ U := filter_subset _ _

/-- **The available set** after `k` roots has at least `|U| - k L` elements when every
blocking set has at most `L` elements (truncated subtraction); at step `i` this is
`|U| - (i - 1) L`. -/
theorem card_avail_ge {L : ℕ} (hN : ∀ x, #(N x) ≤ L) (h : List α) :
    #U - h.length * L ≤ #(avail U N h) := by
  induction h with
  | nil => simp [avail_nil]
  | cons x h ih =>
    rw [avail_cons, List.length_cons, add_mul, one_mul]
    have h1 := le_card_sdiff (N x) (avail U N h)
    have h2 := hN x
    generalize h.length * L = m at ih ⊢
    omega

/-- The closed neighbourhood of `x` in a conflict relation on `U`: `x` itself and the centres
in conflict with `x`. It is the blocking set of `x` for the note's sampler. -/
def closedNbhd (U : Finset α) (conf : α → α → Prop) [DecidableRel conf] (x : α) : Finset α :=
  U.filter fun v => v = x ∨ conf x v

/-- With closed neighbourhoods, a centre is available iff it lies in `U`, differs from every
earlier root and is in conflict with none of them. -/
theorem mem_avail_closedNbhd {conf : α → α → Prop} [DecidableRel conf] {h : List α} {v : α} :
    v ∈ avail U (closedNbhd U conf) h ↔ v ∈ U ∧ ∀ x ∈ h, v ≠ x ∧ ¬ conf x v := by
  simp only [mem_avail, closedNbhd, mem_filter, not_and, not_or]
  constructor
  · rintro ⟨hv, H⟩; exact ⟨hv, fun x hx => H x hx hv⟩
  · rintro ⟨hv, H⟩; exact ⟨hv, fun x hx _ => H x hx⟩

/-- An admissible history (latest first): every root was available when it was drawn. -/
def Adm (U : Finset α) (N : α → Finset α) : List α → Prop
  | [] => True
  | x :: h => x ∈ avail U N h ∧ Adm U N h

/-- Admissible histories are those in `U` where no root lies in the blocking set of an earlier
one. -/
theorem adm_iff {h : List α} :
    Adm U N h ↔ (∀ x ∈ h, x ∈ U) ∧ h.Pairwise fun y x => y ∉ N x := by
  induction h with
  | nil => simp [Adm]
  | cons x h ih =>
    simp only [Adm, ih, mem_avail, List.mem_cons, forall_eq_or_imp, List.pairwise_cons]
    tauto

/-- The roots of an admissible history are distinct when every centre blocks itself. -/
theorem Adm.nodup (hself : ∀ x ∈ U, x ∈ N x) {h : List α} (hh : Adm U N h) : h.Nodup := by
  rw [adm_iff] at hh
  refine List.Pairwise.imp_of_mem ?_ hh.2
  intro y x hy _ hyx heq
  subst heq
  exact hyx (hself y (hh.1 y hy))

/-- With closed neighbourhoods, an admissible history is a list of distinct centres of `U`, no
later root being in conflict with an earlier one: a set of admissible centres. -/
theorem adm_closedNbhd_iff {conf : α → α → Prop} [DecidableRel conf] {h : List α} :
    Adm U (closedNbhd U conf) h ↔
      (∀ x ∈ h, x ∈ U) ∧ h.Pairwise fun y x => y ≠ x ∧ ¬ conf x y := by
  induction h with
  | nil => simp [Adm]
  | cons x h ih =>
    simp only [Adm, ih, mem_avail_closedNbhd, List.mem_cons, forall_eq_or_imp,
      List.pairwise_cons]
    tauto

/-- The histories of `k` roots in `U`, latest first. -/
def seqs (U : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | k + 1 => (U ×ˢ seqs U k).image fun p => p.1 :: p.2

/-- The histories of `k` roots are the lists of length `k` in `U`. -/
theorem mem_seqs {k : ℕ} {s : List α} : s ∈ seqs U k ↔ s.length = k ∧ ∀ x ∈ s, x ∈ U := by
  induction k generalizing s with
  | zero => cases s <;> simp [seqs]
  | succ k ih =>
    cases s with
    | nil => simp [seqs]
    | cons x t => simp [seqs, ih]; tauto

/-- A sum over the histories of `k + 1` roots splits as a sum over the history of the first
`k` and the last root. -/
theorem sum_seqs_succ {M : Type*} [AddCommMonoid M] (k : ℕ) (g : List α → M) :
    ∑ s ∈ seqs U (k + 1), g s = ∑ h ∈ seqs U k, ∑ x ∈ U, g (x :: h) := by
  rw [seqs, sum_image fun p _ q _ hpq => Prod.ext (List.cons.inj hpq).1 (List.cons.inj hpq).2,
    sum_product_right]

/-- The weight of a history under a step kernel `κ`, where `κ h x` is the probability of
drawing `x` after the history `h`: the product of the step probabilities. -/
def wt (κ : List α → α → ℝ) : List α → ℝ
  | [] => 1
  | x :: h => κ h x * wt κ h

/-- A step kernel on `U`: nonnegative, of mass at most one on `U` after every history (mass
less than one when the sampler is stuck). -/
structure IsKernel (U : Finset α) (κ : List α → α → ℝ) : Prop where
  /-- Step probabilities are nonnegative. -/
  nonneg : ∀ h x, 0 ≤ κ h x
  /-- After every history the mass on `U` is at most one. -/
  sum_le_one : ∀ h, ∑ x ∈ U, κ h x ≤ 1

variable {κ : List α → α → ℝ}

omit [DecidableEq α] in
/-- Weights are nonnegative. -/
theorem IsKernel.wt_nonneg (hκ : IsKernel U κ) : ∀ s, 0 ≤ wt κ s
  | [] => zero_le_one
  | x :: h => mul_nonneg (hκ.nonneg h x) (hκ.wt_nonneg h)

/-- The histories of `k` roots have total weight at most one. -/
theorem IsKernel.sum_wt_le_one (hκ : IsKernel U κ) (k : ℕ) : ∑ s ∈ seqs U k, wt κ s ≤ 1 := by
  induction k with
  | zero => simp [seqs, wt]
  | succ k ih =>
    rw [sum_seqs_succ]
    calc ∑ h ∈ seqs U k, ∑ x ∈ U, wt κ (x :: h)
        = ∑ h ∈ seqs U k, (∑ x ∈ U, κ h x) * wt κ h := by
          simp only [wt, sum_mul]
      _ ≤ ∑ h ∈ seqs U k, wt κ h :=
          sum_le_sum fun h _ => mul_le_of_le_one_left (hκ.wt_nonneg h) (hκ.sum_le_one h)
      _ ≤ 1 := ih

/-- The histories of `k` roots have total weight one when the kernel has mass one at every
step before `k`. -/
theorem sum_wt_eq_one {k : ℕ} (hκ : ∀ i < k, ∀ h ∈ seqs U i, ∑ x ∈ U, κ h x = 1) :
    ∑ s ∈ seqs U k, wt κ s = 1 := by
  induction k with
  | zero => simp [seqs, wt]
  | succ k ih =>
    rw [sum_seqs_succ, ← ih fun i hi => hκ i (by omega)]
    refine sum_congr rfl fun h hh => ?_
    simp only [wt, ← sum_mul, hκ k (by omega) h hh, one_mul]

/-- The conditional probability, given the history `h`, that the next root lies in `D`. -/
def stepProb (U : Finset α) (κ : List α → α → ℝ) (D : Finset α) (h : List α) : ℝ :=
  ∑ x ∈ U ∩ D, κ h x

/-- The conditional reading of `stepProb`:
`Pr[history h, next root in D] = stepProb h D · Pr[history h]`. -/
theorem sum_wt_cons (D : Finset α) (h : List α) :
    ∑ x ∈ U ∩ D, wt κ (x :: h) = stepProb U κ D h * wt κ h := by
  simp only [wt, stepProb, sum_mul]

/-- The number of roots of a history that lie in `D`: the note's `|R ∩ D|`. -/
def hitCount (D : Finset α) (s : List α) : ℕ := s.countP (· ∈ D)

/-- A new root adds one to the count iff it lies in `D`. -/
theorem hitCount_cons (D : Finset α) (x : α) (h : List α) :
    hitCount D (x :: h) = hitCount D h + if x ∈ D then 1 else 0 := by
  simp [hitCount, List.countP_cons]

/-- For distinct roots, `hitCount` is the size of `R ∩ D`. -/
theorem hitCount_eq_card {D : Finset α} {s : List α} (hs : s.Nodup) :
    hitCount D s = #(s.toFinset ∩ D) := by
  rw [hitCount, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hs.filter _)]
  congr 1
  ext v; simp

/-- **The expectation bound for any kernel** (the abstract version). If, after every history
of `i` roots, the next root lies in `D` with probability at most `b i`, then
`E[|R ∩ D|] ≤ ∑_{i < k} b i` over the runs of `k` roots. -/
theorem expect_hitCount_le (hκ : IsKernel U κ) (D : Finset α) {k : ℕ} (b : ℕ → ℝ)
    (hb : ∀ i < k, ∀ h ∈ seqs U i, stepProb U κ D h ≤ b i) (hb0 : ∀ i < k, 0 ≤ b i) :
    ∑ s ∈ seqs U k, wt κ s * hitCount D s ≤ ∑ i ∈ range k, b i := by
  induction k with
  | zero => simp [seqs, wt, hitCount]
  | succ k ih =>
    rw [sum_seqs_succ, sum_range_succ]
    have ih' := ih (fun i hi => hb i (by omega)) fun i hi => hb0 i (by omega)
    have key : ∀ h ∈ seqs U k, ∑ x ∈ U, wt κ (x :: h) * hitCount D (x :: h) ≤
        wt κ h * hitCount D h + wt κ h * b k := by
      intro h hh
      have e : ∑ x ∈ U, wt κ (x :: h) * hitCount D (x :: h) =
          wt κ h * hitCount D h * ∑ x ∈ U, κ h x + wt κ h * stepProb U κ D h := by
        simp only [wt, hitCount_cons, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
          mul_add, sum_add_distrib, stepProb, mul_sum, ← sum_ite_mem]
        congr 1
        · exact sum_congr rfl fun x _ => by ring
        · exact sum_congr rfl fun x _ => by split_ifs <;> ring
      rw [e]
      have hw := hκ.wt_nonneg h
      exact add_le_add
        (mul_le_of_le_one_right (mul_nonneg hw (Nat.cast_nonneg _)) (hκ.sum_le_one h))
        (mul_le_mul_of_nonneg_left (hb k (by omega) h hh) hw)
    calc ∑ h ∈ seqs U k, ∑ x ∈ U, wt κ (x :: h) * hitCount D (x :: h)
        ≤ ∑ h ∈ seqs U k, (wt κ h * hitCount D h + wt κ h * b k) := sum_le_sum key
      _ = ∑ h ∈ seqs U k, wt κ h * hitCount D h + (∑ h ∈ seqs U k, wt κ h) * b k := by
          rw [sum_add_distrib, sum_mul]
      _ ≤ ∑ i ∈ range k, b i + 1 * b k := by
          gcongr
          · exact hb0 k (by omega)
          · exact hκ.sum_wt_le_one k
      _ = ∑ i ∈ range k, b i + b k := by rw [one_mul]

/-- **The greedy uniform sampler**: after the history `h`, the next root is uniform on the
available set. -/
noncomputable def greedy (U : Finset α) (N : α → Finset α) (h : List α) (x : α) : ℝ :=
  if x ∈ avail U N h then (#(avail U N h) : ℝ)⁻¹ else 0

/-- The greedy kernel gives the set `S` the mass `|S ∩ avail| / |avail|`. -/
theorem sum_greedy (S : Finset α) (h : List α) :
    ∑ x ∈ S, greedy U N h x = #(S ∩ avail U N h) / #(avail U N h) := by
  simp only [greedy]
  rw [sum_ite_mem, sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- The greedy sampler is a step kernel. -/
theorem isKernel_greedy : IsKernel U (greedy U N) where
  nonneg h x := by unfold greedy; split_ifs <;> positivity
  sum_le_one h := by
    rw [sum_greedy, inter_eq_right.2 (avail_subset h)]
    exact div_self_le_one _

/-- The greedy kernel has mass one when some centre is available. -/
theorem sum_greedy_eq_one {h : List α} (hne : (avail U N h).Nonempty) :
    ∑ x ∈ U, greedy U N h x = 1 := by
  rw [sum_greedy, inter_eq_right.2 (avail_subset h)]
  exact div_self (by exact_mod_cast hne.card_pos.ne')

/-- For the greedy sampler, `Pr[next root ∈ D | h] = |avail ∩ D| / |avail|`. -/
theorem stepProb_greedy (D : Finset α) (h : List α) :
    stepProb U (greedy U N) D h = #(avail U N h ∩ D) / #(avail U N h) := by
  rw [stepProb, sum_greedy]
  congr 3
  ext v
  simp only [mem_inter]
  exact ⟨fun ⟨⟨_, hD⟩, hA⟩ => ⟨hA, hD⟩, fun ⟨hA, hD⟩ => ⟨⟨avail_subset h hA, hD⟩, hA⟩⟩

/-- `i L < u` gives `0 < u - i L` in the reals. -/
theorem cast_sub_pos {i L u : ℕ} (h : i * L < u) : (0 : ℝ) < u - i * L := by
  have : ((i * L : ℕ) : ℝ) < u := by exact_mod_cast h
  push_cast at this
  linarith

/-- **The step bound**: conditionally on any history of `i - 1` roots with `(i - 1) L < |U|`,
`Pr[R_i ∈ D] ≤ |D| / (|U| - (i - 1) L)`. -/
theorem stepProb_greedy_le {L : ℕ} (hN : ∀ x, #(N x) ≤ L) (D : Finset α) {h : List α}
    (hh : h.length * L < #U) :
    stepProb U (greedy U N) D h ≤ #D / ((#U : ℝ) - h.length * L) := by
  rw [stepProb_greedy]
  have h0 := cast_sub_pos hh
  have h1 : (#U : ℝ) - h.length * L ≤ #(avail U N h) := by
    have h2 : #U - h.length * L ≤ #(avail U N h) := card_avail_ge hN h
    have h3 : ((#U - h.length * L : ℕ) : ℝ) = #U - h.length * L := by
      rw [Nat.cast_sub hh.le]; push_cast; ring
    rw [← h3]; exact_mod_cast h2
  calc (#(avail U N h ∩ D) : ℝ) / #(avail U N h) ≤ #D / #(avail U N h) :=
        div_le_div_of_nonneg_right (by exact_mod_cast card_le_card inter_subset_right)
          (Nat.cast_nonneg _)
    _ ≤ #D / ((#U : ℝ) - h.length * L) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) h0 h1

/-- The step bound in joint form:
`Pr[history h, next root in D] ≤ |D| / (|U| - |h| L) · Pr[history h]`. -/
theorem sum_wt_cons_le {L : ℕ} (hN : ∀ x, #(N x) ≤ L) (D : Finset α) {h : List α}
    (hh : h.length * L < #U) :
    ∑ x ∈ U ∩ D, wt (greedy U N) (x :: h) ≤
      #D / ((#U : ℝ) - h.length * L) * wt (greedy U N) h := by
  rw [sum_wt_cons]
  exact mul_le_mul_of_nonneg_right (stepProb_greedy_le hN D hh) (isKernel_greedy.wt_nonneg h)

/-- The expectation bound with the exact sum: `E|R ∩ D| ≤ ∑_{i < r} |D| / (|U| - i L)`. -/
theorem expect_greedy_le_sum {L : ℕ} (hN : ∀ x, #(N x) ≤ L) (D : Finset α) {r : ℕ}
    (hrL : r * L < #U) :
    ∑ s ∈ seqs U r, wt (greedy U N) s * hitCount D s ≤
      ∑ i ∈ range r, (#D : ℝ) / (#U - i * L) := by
  have hiL : ∀ i < r, i * L < #U := fun i hi =>
    lt_of_le_of_lt (Nat.mul_le_mul_right L hi.le) hrL
  refine expect_hitCount_le isKernel_greedy D _ (fun i hi h hh => ?_)
    fun i hi => div_nonneg (Nat.cast_nonneg _) (cast_sub_pos (hiL i hi)).le
  have hlen := (mem_seqs.1 hh).1
  subst hlen
  exact stepProb_greedy_le hN D (hiL _ hi)

/-- **The expectation bound**: `E|R ∩ D| ≤ r |D| / (|U| - r L)` when `r L < |U|`. -/
theorem expect_greedy_le {L : ℕ} (hN : ∀ x, #(N x) ≤ L) (D : Finset α) {r : ℕ}
    (hrL : r * L < #U) :
    ∑ s ∈ seqs U r, wt (greedy U N) s * hitCount D s ≤ r * #D / ((#U : ℝ) - r * L) := by
  refine (expect_greedy_le_sum hN D hrL).trans ?_
  have h0 := cast_sub_pos hrL
  calc ∑ i ∈ range r, (#D : ℝ) / (#U - i * L) ≤ ∑ _i ∈ range r, (#D : ℝ) / (#U - r * L) :=
        sum_le_sum fun i hi => by
          have hi' : (i : ℝ) ≤ r := by exact_mod_cast (mem_range.1 hi).le
          refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) h0 ?_
          have : (i : ℝ) * L ≤ r * L := mul_le_mul_of_nonneg_right hi' (Nat.cast_nonneg _)
          linarith
    _ = r * #D / ((#U : ℝ) - r * L) := by
        rw [sum_const, card_range, nsmul_eq_mul, mul_div_assoc]

/-- The greedy sampler never gets stuck before `r` roots when `r L < |U|`: the runs have total
weight one. -/
theorem sum_wt_greedy {L : ℕ} (hN : ∀ x, #(N x) ≤ L) {r : ℕ} (hrL : r * L < #U) :
    ∑ s ∈ seqs U r, wt (greedy U N) s = 1 := by
  refine sum_wt_eq_one fun i hi h hh => sum_greedy_eq_one ?_
  have hlen := (mem_seqs.1 hh).1
  have h1 := card_avail_ge (U := U) hN h
  have h2 : i * L < #U := lt_of_le_of_lt (Nat.mul_le_mul_right L hi.le) hrL
  rw [hlen] at h1
  rw [← card_pos]
  generalize i * L = m at h1 h2
  omega

/-- The support of the greedy sampler consists of admissible histories. -/
theorem adm_of_wt_ne_zero : ∀ {s : List α}, wt (greedy U N) s ≠ 0 → Adm U N s
  | [], _ => trivial
  | x :: h, hs => by
    rw [wt] at hs
    refine ⟨?_, adm_of_wt_ne_zero (right_ne_zero_of_mul hs)⟩
    by_contra hx
    exact left_ne_zero_of_mul hs (by simp [greedy, hx])

/-! ## Part 2. The law of the roots and Markov's inequality -/

/-- The sample space of the roots: the runs of `r` roots in `U`. -/
abbrev Runs (U : Finset α) (r : ℕ) : Type _ := {s : List α // s ∈ seqs U r}

/-- The law of the greedy sampler on the runs of `r` roots. -/
noncomputable def law (U : Finset α) (N : α → Finset α) (r : ℕ) : Runs U r → ℝ :=
  fun s => wt (greedy U N) s.1

/-- The law of the roots is a probability when `r L < |U|`. -/
theorem isProb_law {L : ℕ} (hN : ∀ x, #(N x) ≤ L) {r : ℕ} (hrL : r * L < #U) :
    IsProb (law U N r) where
  nonneg s := isKernel_greedy.wt_nonneg s.1
  sum_eq_one := (sum_coe_sort (seqs U r) (wt (greedy U N))).trans (sum_wt_greedy hN hrL)

/-- A run of positive weight is an admissible list of `r` roots. -/
theorem law_support {r : ℕ} {s : Runs U r} (hs : law U N r s ≠ 0) :
    Adm U N s.1 ∧ s.1.length = r :=
  ⟨adm_of_wt_ne_zero hs, (mem_seqs.1 s.2).1⟩

/-- The expectation bound for the law of the roots. -/
theorem expect_law {L : ℕ} (hN : ∀ x, #(N x) ≤ L) (D : Finset α) {r : ℕ} (hrL : r * L < #U) :
    ∑ s, law U N r s * hitCount D s.1 ≤ r * #D / ((#U : ℝ) - r * L) :=
  (sum_coe_sort (seqs U r) fun s => wt (greedy U N) s * hitCount D s).trans_le
    (expect_greedy_le hN D hrL)

omit [DecidableEq α] in
/-- **Markov's inequality** for finite weights: `Pr[f ≥ t] ≤ E[f] / t` for `f ≥ 0`, `t > 0`. -/
theorem markov {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {f : Ω → ℝ}
    (hf : ∀ ω, 0 ≤ f ω) {t : ℝ} (ht : 0 < t) :
    prob μ {ω | t ≤ f ω} ≤ (∑ ω, μ ω * f ω) / t := by
  rw [le_div_iff₀ ht, prob, sum_mul]
  refine sum_le_sum fun ω _ => ?_
  by_cases h : t ≤ f ω
  · rw [Set.indicator_of_mem (show ω ∈ {ω | t ≤ f ω} from h)]
    exact mul_le_mul_of_nonneg_left h (hμ ω)
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | t ≤ f ω} from h), zero_mul]
    exact mul_nonneg (hμ ω) (hf ω)

/-- **Markov for the roots**: `Pr_R[|R ∩ D| ≥ δ r] ≤ β / δ` with `β = |D| / (|U| - r L)`. -/
theorem prob_hitCount_ge {L : ℕ} (hN : ∀ x, #(N x) ≤ L) (D : Finset α) {r : ℕ}
    (hrL : r * L < #U) (hr : 0 < r) {δ : ℝ} (hδ : 0 < δ) :
    prob (law U N r) {s | δ * r ≤ hitCount D s.1} ≤ #D / ((#U : ℝ) - r * L) / δ := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  refine (markov (isProb_law hN hrL).nonneg (fun s => Nat.cast_nonneg _)
    (mul_pos hδ hr')).trans ?_
  rw [div_le_div_iff₀ (mul_pos hδ hr') hδ]
  calc (∑ s, law U N r s * hitCount D s.1) * δ ≤ (r * #D / ((#U : ℝ) - r * L)) * δ :=
        mul_le_mul_of_nonneg_right (expect_law hN D hrL) hδ.le
    _ = #D / ((#U : ℝ) - r * L) * (δ * r) := by ring

/-- **Most roots avoid `D`**: `Pr_R[J_R ≥ (1 - δ) r] ≥ 1 - β / δ` with `J_R = r - |R ∩ D|`, for
every `β ≥ |D| / (|U| - r L)`. -/
theorem prob_roots_good {L : ℕ} (hN : ∀ x, #(N x) ≤ L) (D : Finset α) {r : ℕ}
    (hrL : r * L < #U) (hr : 0 < r) {δ β : ℝ} (hδ : 0 < δ)
    (hβ : #D / ((#U : ℝ) - r * L) ≤ β) :
    1 - β / δ ≤ prob (law U N r) {s | (1 - δ) * r ≤ (r : ℝ) - hitCount D s.1} := by
  have hP := isProb_law hN hrL
  have hc := prob_add_compl (law U N r) {s | δ * r ≤ hitCount D s.1}
  rw [hP.sum_eq_one] at hc
  have h1 := prob_hitCount_ge hN D hrL hr hδ
  have h2 : #D / ((#U : ℝ) - r * L) / δ ≤ β / δ := div_le_div_of_nonneg_right hβ hδ.le
  have h3 : prob (law U N r) {s | δ * r ≤ hitCount D s.1}ᶜ ≤
      prob (law U N r) {s | (1 - δ) * r ≤ (r : ℝ) - hitCount D s.1} :=
    prob_mono hP.nonneg fun s hs => by
      have hs' : ¬ δ * r ≤ hitCount D s.1 := hs
      show (1 - δ) * r ≤ (r : ℝ) - hitCount D s.1
      linarith [not_le.1 hs']
  linarith

end Sampler

/-! ## Part 3. Double counting over `(Z, R)` -/

section Double

variable {Z R : Type*} [Fintype Z] [Fintype R]

/-- The joint probability of `E` under independent `Z` and `R`, integrated over `Z` first. -/
theorem prob_prod_eq_left (μ : Z → ℝ) (ν : R → ℝ) (E : Z → R → Prop) :
    prob (fun p : Z × R => μ p.1 * ν p.2) {p | E p.1 p.2} = ∑ z, μ z * prob ν {y | E z y} := by
  classical
  simp only [prob, Set.indicator_apply, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
  by_cases h : E z y
  · rw [ite_eq_left (show (z, y) ∈ {p : Z × R | E p.1 p.2} from h),
      ite_eq_left (show y ∈ {y | E z y} from h)]
  · rw [ite_eq_right (show (z, y) ∉ {p : Z × R | E p.1 p.2} from h),
      ite_eq_right (show y ∉ {y | E z y} from h), mul_zero]

/-- The joint probability of `E` under independent `Z` and `R`, integrated over `R` first. -/
theorem prob_prod_eq_right (μ : Z → ℝ) (ν : R → ℝ) (E : Z → R → Prop) :
    prob (fun p : Z × R => μ p.1 * ν p.2) {p | E p.1 p.2} = ∑ y, ν y * prob μ {z | E z y} := by
  classical
  rw [prob_prod_eq_left]
  simp only [prob, Set.indicator_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  by_cases h : E z y
  · rw [ite_eq_left (show y ∈ {y | E z y} from h), ite_eq_left (show z ∈ {z | E z y} from h)]; ring
  · rw [ite_eq_right (show y ∉ {y | E z y} from h),
      ite_eq_right (show z ∉ {z | E z y} from h)]
    ring

/-- **Double counting over `(Z, R)`**, with `R` independent of `Z`. If every `z ∈ S` has
`Pr_R[E(z, R)] ≥ c` and every `R` in the support of `ν` has `Pr_Z[E(·, R)] ≤ P`, then
`c Pr[S] ≤ Pr_{Z,R}[E] ≤ P`. -/
theorem double_counting {μ : Z → ℝ} {ν : R → ℝ} (hμ : ∀ z, 0 ≤ μ z) (hν : IsProb ν)
    (S : Set Z) (E : Z → R → Prop) {c P : ℝ}
    (hS : ∀ z ∈ S, c ≤ prob ν {y | E z y})
    (hP : ∀ y, ν y ≠ 0 → prob μ {z | E z y} ≤ P) :
    prob μ S * c ≤ prob (fun p : Z × R => μ p.1 * ν p.2) {p | E p.1 p.2} ∧
      prob (fun p : Z × R => μ p.1 * ν p.2) {p | E p.1 p.2} ≤ P := by
  classical
  constructor
  · rw [prob_prod_eq_left, prob, sum_mul]
    refine sum_le_sum fun z _ => ?_
    rw [Set.indicator_apply]
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left (hS z h) (hμ z)
    · rw [zero_mul]; exact mul_nonneg (hμ z) (prob_nonneg hν.nonneg _)
  · rw [prob_prod_eq_right]
    calc ∑ y, ν y * prob μ {z | E z y} ≤ ∑ y, ν y * P := sum_le_sum fun y _ => by
          by_cases hy : ν y = 0
          · rw [hy, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hP y hy) (hν.nonneg y)
      _ = P := by rw [← sum_mul, hν.sum_eq_one, one_mul]

/-- Double counting with a good set of mass at least `ρ - ε₀`: `(ρ - ε₀) c ≤ P`. -/
theorem mul_le_of_double_counting {μ : Z → ℝ} {ν : R → ℝ} (hμ : ∀ z, 0 ≤ μ z) (hν : IsProb ν)
    (S : Set Z) (E : Z → R → Prop) {ρ ε₀ c P : ℝ} (hc : 0 ≤ c) (hρ : ρ - ε₀ ≤ prob μ S)
    (hS : ∀ z ∈ S, c ≤ prob ν {y | E z y})
    (hP : ∀ y, ν y ≠ 0 → prob μ {z | E z y} ≤ P) :
    (ρ - ε₀) * c ≤ P := by
  have h := double_counting hμ hν S E hS hP
  nlinarith [h.1, h.2, mul_le_mul_of_nonneg_right hρ hc]

/-- **The division step**: `ρ ≤ ε₀ + P / c` when `c > 0`. -/
theorem le_add_div_of_double_counting {μ : Z → ℝ} {ν : R → ℝ} (hμ : ∀ z, 0 ≤ μ z)
    (hν : IsProb ν) (S : Set Z) (E : Z → R → Prop) {ρ ε₀ c P : ℝ} (hc : 0 < c)
    (hρ : ρ - ε₀ ≤ prob μ S) (hS : ∀ z ∈ S, c ≤ prob ν {y | E z y})
    (hP : ∀ y, ν y ≠ 0 → prob μ {z | E z y} ≤ P) :
    ρ ≤ ε₀ + P / c := by
  have h := mul_le_of_double_counting hμ hν S E hc.le hρ hS hP
  rw [← sub_le_iff_le_add', le_div_iff₀ hc]
  exact h

end Double

/-! ## Part 4. Assembly: the transfer theorem -/

section Transfer

variable {V G W Γ : Type*} [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G]
  [Fintype W] [DecidableEq Γ]

/-- **Robust rigidity at `z`** in the window `T` (the note's hypothesis 1, `T = ⌊α m⌋`):
every `w` with `d(F(w), F(z)) ≤ T` has `3 d(w, z) ≤ 2 d(F(w), F(z))`. -/
def RigidAt (F : (V → G) → W → Γ) (T : ℕ) (z : V → G) : Prop :=
  ∀ w, hammingDist (F w) (F z) ≤ T → 3 * hammingDist w z ≤ 2 * hammingDist (F w) (F z)

/-- The set of the variables where `w` and `z` differ. -/
def wrong (w z : V → G) : Finset V := univ.filter fun v => w v ≠ z v

omit [DecidableEq V] [Fintype G] [Fintype W] [DecidableEq Γ] in
/-- `|wrong w z| = d(w, z)`. -/
theorem card_wrong (w z : V → G) : #(wrong w z) = hammingDist w z := rfl

/-- The number of roots where `w` agrees with `z`: the note's `J_R`. -/
def correct (w z : V → G) (R : List V) : ℕ := R.countP fun v => w v = z v

omit [Fintype G] [Fintype W] [DecidableEq Γ] in
/-- `J_R = r - |R ∩ D|` with `D` the set where `w` is wrong. -/
theorem correct_add_hitCount (w z : V → G) (R : List V) :
    correct w z R + hitCount (wrong w z) R = R.length := by
  rw [List.length_eq_countP_add_countP (fun v => decide (w v = z v)), correct, hitCount]
  congr 1
  refine List.countP_congr fun v _ => ?_
  simp [wrong]

omit [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G] [Fintype W] [DecidableEq Γ] in
/-- `Pr[E] ≤ Pr[A] + Pr[B]` when `E ⊆ A ∪ B`. -/
theorem prob_le_add {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {E A B : Set Ω}
    (h : E ⊆ A ∪ B) : prob μ E ≤ prob μ A + prob μ B := by
  classical
  simp only [prob, Set.indicator_apply, ← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  have := hμ ω
  by_cases hE : ω ∈ E
  · rcases h hE with hA | hB
    · rw [ite_eq_left hE, ite_eq_left hA]; split_ifs <;> linarith
    · rw [ite_eq_left hE, ite_eq_left hB]; split_ifs <;> linarith
  · rw [ite_eq_right hE]; split_ifs <;> linarith

/-- **The transfer theorem** with explicit error terms. The hidden word `z` has law `μ`, the
output `w z` does not depend on the roots, and the roots follow the greedy sampler. If `z` is
robustly rigid in the window `T ≥ t` off a set of mass `ε₀`, and every admissible list of `r`
roots has `Pr_Z[J_R ≥ (1 - δ) r] ≤ P`, then with `β = (2t/3) / (|U| - r L) < δ`,
`Pr_Z[d(F(w), F(z)) ≤ t] ≤ ε₀ + P / (1 - β / δ)`. -/
theorem transfer {μ : (V → G) → ℝ} (hμ : IsProb μ) (F : (V → G) → W → Γ)
    (w : (V → G) → V → G) {U : Finset V} {N : V → Finset V} {L r T t : ℕ}
    (hN : ∀ x, #(N x) ≤ L) (hrL : r * L < #U) (hr : 0 < r) (htT : t ≤ T) {δ ε₀ P : ℝ}
    (hδ : 0 < δ) (hβδ : 2 * t / 3 / ((#U : ℝ) - r * L) < δ)
    (hrig : prob μ {z | ¬ RigidAt F T z} ≤ ε₀)
    (hdp : ∀ R : List V, R.length = r → Adm U N R →
      prob μ {z | (1 - δ) * r ≤ correct (w z) z R} ≤ P) :
    prob μ {z | hammingDist (F (w z)) (F z) ≤ t} ≤
      ε₀ + P / (1 - 2 * t / 3 / ((#U : ℝ) - r * L) / δ) := by
  set β : ℝ := 2 * t / 3 / ((#U : ℝ) - r * L) with hβ
  have hu := cast_sub_pos hrL
  have hc : 0 < 1 - β / δ := by
    have : β / δ < 1 := (div_lt_one hδ).2 hβδ
    linarith
  set S : Set (V → G) := {z | RigidAt F T z ∧ hammingDist (F (w z)) (F z) ≤ t}
  have hρ : prob μ {z | hammingDist (F (w z)) (F z) ≤ t} - ε₀ ≤ prob μ S := by
    have := prob_le_add hμ.nonneg (E := {z | hammingDist (F (w z)) (F z) ≤ t}) (A := S)
      (B := {z | ¬ RigidAt F T z}) fun z hz => by
        by_cases hz' : RigidAt F T z
        · exact Or.inl ⟨hz', hz⟩
        · exact Or.inr hz'
    linarith
  refine le_add_div_of_double_counting hμ.nonneg (isProb_law hN hrL) S
    (fun z (s : Runs U r) => (1 - δ) * r ≤ correct (w z) z s.1) hc hρ ?_ ?_
  · rintro z ⟨hrz, hzt⟩
    have h3 : 3 * hammingDist (w z) z ≤ 2 * t :=
      (hrz (w z) (hzt.trans htT)).trans (Nat.mul_le_mul_left 2 hzt)
    have hD : (#(wrong (w z) z) : ℝ) / ((#U : ℝ) - r * L) ≤ β := by
      refine div_le_div_of_nonneg_right ?_ hu.le
      rw [card_wrong]
      have : (3 : ℝ) * hammingDist (w z) z ≤ 2 * t := by exact_mod_cast h3
      linarith
    refine (prob_roots_good hN (wrong (w z) z) hrL hr hδ hD).trans
      (prob_mono (isProb_law hN hrL).nonneg fun s hs => ?_)
    have hs' : (1 - δ) * r ≤ (r : ℝ) - hitCount (wrong (w z) z) s.1 := hs
    have hlen := (mem_seqs.1 s.2).1
    have e := correct_add_hitCount (w z) z s.1
    rw [hlen] at e
    show (1 - δ) * r ≤ (correct (w z) z s.1 : ℝ)
    have e' : (correct (w z) z s.1 : ℝ) + hitCount (wrong (w z) z) s.1 = r := by
      exact_mod_cast e
    linarith
  · intro s hs
    obtain ⟨hadm, hlen⟩ := law_support hs
    exact hdp s.1 hlen hadm

/-- **The note's theorem**: with rigidity off a set of mass `e^{-c n}` and the direct-product
tail `Pr_Z[J_R ≥ q r] ≤ (100/99) 2^a e^{-r D(q‖p)}` for every admissible `R` and
`p < q < 1`, for `β < δ < 1 - p`,
`ρ ≤ e^{-c n} + (100/99) 2^a e^{-r D(1 - δ‖p)} / (1 - β / δ)`. -/
theorem transfer_note {μ : (V → G) → ℝ} (hμ : IsProb μ) (F : (V → G) → W → Γ)
    (w : (V → G) → V → G) {U : Finset V} {N : V → Finset V} {L r T t a : ℕ}
    (hN : ∀ x, #(N x) ≤ L) (hrL : r * L < #U) (hr : 0 < r) (htT : t ≤ T) {δ p c n : ℝ}
    (hβδ : 2 * t / 3 / ((#U : ℝ) - r * L) < δ) (hδp : δ < 1 - p)
    (hrig : prob μ {z | ¬ RigidAt F T z} ≤ Real.exp (-(c * n)))
    (hdp : ∀ R : List V, R.length = r → Adm U N R → ∀ q : ℝ, p < q → q < 1 →
      prob μ {z | q * r ≤ correct (w z) z R} ≤
        100 / 99 * 2 ^ a * Real.exp (-(r * kl q p))) :
    prob μ {z | hammingDist (F (w z)) (F z) ≤ t} ≤
      Real.exp (-(c * n)) + 100 / 99 * 2 ^ a * Real.exp (-(r * kl (1 - δ) p)) /
        (1 - 2 * t / 3 / ((#U : ℝ) - r * L) / δ) := by
  have hδ : 0 < δ := lt_of_le_of_lt (div_nonneg (by positivity) (cast_sub_pos hrL).le) hβδ
  exact transfer hμ F w hN hrL hr htT hδ hβδ hrig fun R hR hadm =>
    hdp R hR hadm (1 - δ) (by linarith) (by linarith)

end Transfer

/-! ## Part 5. Consequences -/

section Consequences

open Real Filter Topology

/-- `β / (√β + x) ≤ √β` for `β, x ≥ 0`. -/
theorem div_sqrt_add_le {β x : ℝ} (hβ : 0 ≤ β) (hx : 0 ≤ x) : β / (√β + x) ≤ √β := by
  rcases hβ.eq_or_lt with h | h
  · subst h; simp
  · have hs : 0 < √β := Real.sqrt_pos.2 h
    rw [div_le_iff₀ (by linarith)]
    nlinarith [Real.mul_self_sqrt hβ, mul_nonneg hs.le hx]

/-- `β ≤ √β` on `[0, 1]`. -/
theorem le_sqrt_of_le_one {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) : β ≤ √β := by
  have h1 : √β ≤ 1 := Real.sqrt_le_one.2 hβ1
  nlinarith [Real.mul_self_sqrt hβ0, Real.sqrt_nonneg β]

/-- **The choice `δ = √β + r^{-1/2}`**: for `0 ≤ β < 1` and `r > 0`, `β < δ`, `β / δ ≤ √β` and
`1 - β / δ ≥ 1 - √β > 0`. -/
theorem sqrt_choice {β : ℝ} {r : ℕ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hr : 0 < r) :
    β < √β + (√r)⁻¹ ∧ β / (√β + (√r)⁻¹) ≤ √β ∧ 0 < 1 - √β ∧
      1 - √β ≤ 1 - β / (√β + (√r)⁻¹) := by
  have hx : 0 < (√(r : ℝ))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hr))
  have h1 := div_sqrt_add_le hβ0 hx.le
  have h2 : √β < 1 := by
    have := Real.sqrt_lt_sqrt hβ0 hβ1
    rwa [Real.sqrt_one] at this
  refine ⟨by linarith [le_sqrt_of_le_one hβ0 hβ1.le], h1, by linarith, by linarith⟩

/-- `q ln (q/a) - q ln (q/b) = q ln (b/a)`, also at `q = 0`. -/
theorem mul_log_div_sub (q : ℝ) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    q * Real.log (q / a) - q * Real.log (q / b) = q * Real.log (b / a) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · rw [Real.log_div hq ha, Real.log_div hq hb, Real.log_div hb ha]; ring

/-- The difference of two divergences from the same `q`. -/
theorem kl_sub_kl (q : ℝ) {p p' : ℝ} (hp : p ≠ 0) (hp1 : p ≠ 1) (hp' : p' ≠ 0) (hp1' : p' ≠ 1) :
    kl q p - kl q p' = q * Real.log (p' / p) + (1 - q) * Real.log ((1 - p') / (1 - p)) := by
  have h1 := mul_log_div_sub q hp hp'
  have h2 := mul_log_div_sub (1 - q) (sub_ne_zero.2 hp1.symm) (sub_ne_zero.2 hp1'.symm)
  rw [kl, kl]
  linarith

/-- `x ln (2x) = x ln 2 + x ln x`, also at `x = 0`. -/
theorem mul_log_div_half (x : ℝ) :
    x * Real.log (x / (1 / 2)) = x * Real.log 2 + x * Real.log x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [show x / (1 / 2) = 2 * x by ring, Real.log_mul two_ne_zero hx]; ring

/-- **`D(1 - δ‖1/2) = ln 2 - h(δ)`**, for every real `δ` (natural logarithms). -/
theorem kl_one_sub_half (δ : ℝ) : kl (1 - δ) (1 / 2) = Real.log 2 - binEntropy δ := by
  rw [kl, binEntropy, Real.log_inv, Real.log_inv, show 1 - (1 - δ) = δ by ring,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_log_div_half, mul_log_div_half]
  ring

/-- **Moving `p` away from `1/2`**: `D(q‖p) ≥ D(q‖1/2) - (2p - 1)(2q - 1)` for
`q ∈ [0, 1]` and `p ∈ (0, 1)`. -/
theorem kl_half_sub_le {q p : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) :
    kl q (1 / 2) - (2 * p - 1) * (2 * q - 1) ≤ kl q p := by
  have e := kl_sub_kl q (p := 1 / 2) (p' := p) (by norm_num) (by norm_num) hp0.ne' hp1.ne
  have h1 : Real.log (p / (1 / 2)) ≤ 2 * p - 1 := by
    have := Real.log_le_sub_one_of_pos (show 0 < p / (1 / 2) by positivity)
    rw [show p / (1 / 2) = 2 * p by ring] at this ⊢; linarith
  have h2 : Real.log ((1 - p) / (1 - 1 / 2)) ≤ 1 - 2 * p := by
    have := Real.log_le_sub_one_of_pos (show 0 < (1 - p) / (1 - 1 / 2) by
      apply div_pos <;> linarith)
    rw [show (1 - p) / (1 - 1 / 2) = 2 * (1 - p) by ring] at this ⊢; linarith
  have h3 := mul_le_mul_of_nonneg_left h1 hq0
  have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hq1)
  nlinarith

/-- **`D(1 - δ‖p) ≥ ln 2 - h(δ) - 2η`** when `p ≤ 1/2 + η`, `η ≥ 0` and `0 ≤ δ ≤ 1/2`. -/
theorem kl_one_sub_ge {δ p η : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hp0 : 0 < p) (hp1 : p < 1)
    (hη : 0 ≤ η) (hpη : p ≤ 1 / 2 + η) :
    Real.log 2 - binEntropy δ - 2 * η ≤ kl (1 - δ) p := by
  have h := kl_half_sub_le (q := 1 - δ) (by linarith) (by linarith) hp0 hp1
  rw [kl_one_sub_half] at h
  have h1 : (2 * p - 1) * (2 * (1 - δ) - 1) ≤ 2 * η * (2 * (1 - δ) - 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  nlinarith

/-- **Monotonicity in `p`**: `D(q‖·)` is decreasing on `(0, q]`; in particular
`D(q‖p) ≥ D(q‖1/2)` for `p ≤ 1/2 ≤ q`. -/
theorem kl_le_kl_of_le {q p p' : ℝ} (hq1 : q ≤ 1) (hp : 0 < p) (hpp : p ≤ p') (hpq : p' ≤ q)
    (hp1' : p' < 1) : kl q p' ≤ kl q p := by
  have hp' : 0 < p' := lt_of_lt_of_le hp hpp
  have hq0 : 0 ≤ q := by linarith
  have e := kl_sub_kl q hp.ne' (by linarith) hp'.ne' hp1'.ne
  have h1 : q * (1 - p / p') ≤ q * Real.log (p' / p) := by
    refine mul_le_mul_of_nonneg_left ?_ hq0
    have := Real.one_sub_inv_le_log_of_pos (div_pos hp' hp)
    rwa [inv_div] at this
  have h2 : (1 - q) * (1 - (1 - p) / (1 - p')) ≤ (1 - q) * Real.log ((1 - p') / (1 - p)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have := Real.one_sub_inv_le_log_of_pos (show 0 < (1 - p') / (1 - p) by
      apply div_pos <;> linarith)
    rwa [inv_div] at this
  have h3 : 0 ≤ q * (1 - p / p') + (1 - q) * (1 - (1 - p) / (1 - p')) := by
    have e3 : q * (1 - p / p') + (1 - q) * (1 - (1 - p) / (1 - p')) =
        (p' - p) * (q - p') / (p' * (1 - p')) := by
      have : (1 : ℝ) - p' ≠ 0 := by linarith
      field_simp
      ring
    rw [e3]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_pos hp' (by linarith)).le
  linarith

/-- `D(1 - δ‖1/2)` is decreasing in `δ` on `[0, 1/2]`. -/
theorem kl_one_sub_half_anti {δ δ' : ℝ} (h0 : 0 ≤ δ) (h : δ ≤ δ') (h1 : δ' ≤ 1 / 2) :
    kl (1 - δ') (1 / 2) ≤ kl (1 - δ) (1 / 2) := by
  rw [kl_one_sub_half, kl_one_sub_half]
  have hh : (1 : ℝ) / 2 = 2⁻¹ := one_div 2
  have := Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨by linarith, by linarith⟩ h
  linarith

/-- `D(1 - δ‖1/2) → ln 2` as `δ → 0`. -/
theorem tendsto_kl_one_sub_half :
    Tendsto (fun δ => kl (1 - δ) (1 / 2)) (𝓝 0) (𝓝 (Real.log 2)) := by
  simp_rw [kl_one_sub_half]
  have := Real.binEntropy_continuous.tendsto 0
  rw [binEntropy_zero] at this
  simpa using (tendsto_const_nhds (x := Real.log 2)).sub this

/-- **The linear case**: if `β ≤ 2τ/3 < δ` then `1 - β / δ ≥ 1 - (2τ/3) / δ > 0`. -/
theorem linear_factor {β τ δ : ℝ} (hτ : 0 ≤ τ) (hβ : β ≤ 2 * τ / 3) (hτδ : 2 * τ / 3 < δ) :
    0 < 1 - 2 * τ / 3 / δ ∧ 1 - 2 * τ / 3 / δ ≤ 1 - β / δ := by
  have hδ : 0 < δ := by linarith
  constructor
  · have := (div_lt_one hδ).2 hτδ; linarith
  · have := div_le_div_of_nonneg_right hβ hδ.le; linarith

/-- `β ≤ (2τ/3) / (1 - ε)` when `t ≤ τ n` and `|U| - r L ≥ (1 - ε) n > 0`: the note's
`β_n ≤ 2τ/3 + o(1)`. -/
theorem beta_le_of_linear {t τ n u ε : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ τ * n)
    (hn : 0 < (1 - ε) * n) (hu : (1 - ε) * n ≤ u) : 2 * t / 3 / u ≤ 2 * τ / 3 / (1 - ε) := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have he : 1 - ε ≠ 0 := by rintro h; rw [h, zero_mul] at hn; exact lt_irrefl 0 hn
  calc 2 * t / 3 / u ≤ 2 * t / 3 / ((1 - ε) * n) :=
        div_le_div_of_nonneg_left (by positivity) hn hu
    _ ≤ 2 * (τ * n) / 3 / ((1 - ε) * n) := div_le_div_of_nonneg_right (by linarith) hn.le
    _ = 2 * τ / 3 / (1 - ε) := by field_simp

/-- `⌊u / (L k)⌋ L k ≤ u`. -/
theorem floor_mul_le {u L k : ℝ} (hu : 0 ≤ u) (hL : 0 < L) (hk : 0 < k) :
    (⌊u / (L * k)⌋₊ : ℝ) * L * k ≤ u := by
  have := Nat.floor_le (div_nonneg hu (mul_pos hL hk).le)
  rw [le_div_iff₀ (mul_pos hL hk)] at this
  calc (⌊u / (L * k)⌋₊ : ℝ) * L * k = ⌊u / (L * k)⌋₊ * (L * k) := by ring
    _ ≤ u := this

/-- **The choice `r = ⌊|U| / (L k)⌋`** (the note's `k = log n`): for `k > 1`, `r L < |U|` and
`|U| - r L ≥ (1 - 1/k) |U|`. -/
theorem r_choice {u L : ℕ} {k : ℝ} (hL : 0 < L) (hk : 1 < k) (hu : 0 < u) :
    ⌊(u : ℝ) / (L * k)⌋₊ * L < u ∧
      (1 - 1 / k) * u ≤ (u : ℝ) - (⌊(u : ℝ) / (L * k)⌋₊ : ℕ) * L := by
  have hk0 : 0 < k := by linarith
  have h := floor_mul_le (Nat.cast_nonneg u) (by exact_mod_cast hL : (0 : ℝ) < L) hk0
  set r := ⌊(u : ℝ) / (L * k)⌋₊
  have hx : (r : ℝ) * L ≤ u / k := by rw [le_div_iff₀ hk0]; exact h
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  constructor
  · have : (r : ℝ) * L < u := lt_of_le_of_lt hx (div_lt_self hu' hk)
    exact_mod_cast this
  · have e : (1 - 1 / k) * u = u - u / k := by ring
    linarith

/-- **The advice rate**: if `ρ > ε₀` and `ρ ≤ ε₀ + (100/99) 2^a e^{-r D} / c`, then
`a ln 2 ≥ r D + ln ((ρ - ε₀) c) - ln (100/99)`. -/
theorem advice_rate {ρ ε₀ c D : ℝ} {a r : ℕ} (hc : 0 < c) (hρ : ε₀ < ρ)
    (h : ρ ≤ ε₀ + 100 / 99 * 2 ^ a * Real.exp (-(r * D)) / c) :
    r * D + Real.log ((ρ - ε₀) * c) - Real.log (100 / 99) ≤ a * Real.log 2 := by
  refine PlantedReads.advice_lower_bound (mul_pos (sub_pos.2 hρ) hc) ?_
  rw [← le_div_iff₀ hc]
  linarith

/-- The advice rate with `p ≤ 1/2 + η`:
`a ln 2 ≥ r (ln 2 - h(δ) - 2η) + ln ((ρ - ε₀) c) - ln (100/99)`, i.e.
`a ≥ (1 - H₂(δ) - 2η / ln 2) r - O(1) - log₂ (1 / ((ρ - ε₀) c))`. -/
theorem advice_rate_half {ρ ε₀ c δ p η : ℝ} {a r : ℕ} (hc : 0 < c) (hρ : ε₀ < ρ)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hp0 : 0 < p) (hp1 : p < 1) (hη : 0 ≤ η)
    (hpη : p ≤ 1 / 2 + η)
    (h : ρ ≤ ε₀ + 100 / 99 * 2 ^ a * Real.exp (-(r * kl (1 - δ) p)) / c) :
    r * (Real.log 2 - binEntropy δ - 2 * η) + Real.log ((ρ - ε₀) * c) - Real.log (100 / 99) ≤
      a * Real.log 2 := by
  have h1 := advice_rate hc hρ h
  have h2 := mul_le_mul_of_nonneg_left (kl_one_sub_ge hδ0 hδ hp0 hp1 hη hpη)
    (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
  linarith

/-- The bound `K e^{-r D} / c` decreases when `D` and `c` increase. -/
theorem bound_mono {K D D' c c' : ℝ} {r : ℕ} (hK : 0 ≤ K) (hD : D' ≤ D) (hc' : 0 < c')
    (hc : c' ≤ c) : K * Real.exp (-(r * D)) / c ≤ K * Real.exp (-(r * D')) / c' := by
  have he : Real.exp (-(r * D)) ≤ Real.exp (-(r * D')) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg r)))
  calc K * Real.exp (-(r * D)) / c ≤ K * Real.exp (-(r * D)) / c' :=
        div_le_div_of_nonneg_left (by positivity) hc' hc
    _ ≤ K * Real.exp (-(r * D')) / c' :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he hK) hc'.le

end Consequences

/-! ## Part 6. The two regimes of the note, non-asymptotic -/

section Regimes

variable {V G W Γ : Type*} [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G]
  [Fintype W] [DecidableEq Γ]

/-- **The regime `t = o(n)`**, non-asymptotic: with `δ = √β + r^{-1/2} ≤ 1/2`, `β < 1` and
`p ≤ 1/2 + η`,
`ρ ≤ e^{-c n} + (100/99) 2^a e^{-r (ln 2 - h(δ) - 2η)} / (1 - √β)`. -/
theorem transfer_sqrt {μ : (V → G) → ℝ} (hμ : IsProb μ) (F : (V → G) → W → Γ)
    (w : (V → G) → V → G) {U : Finset V} {N : V → Finset V} {L r T t a : ℕ}
    (hN : ∀ x, #(N x) ≤ L) (hrL : r * L < #U) (hr : 0 < r) (htT : t ≤ T) {β δ p c η : ℝ}
    (hβ : β = 2 * t / 3 / ((#U : ℝ) - r * L)) (hδ : δ = √β + (√r)⁻¹) (hβ1 : β < 1)
    (hδ2 : δ ≤ 1 / 2) (hδp : δ < 1 - p) (hp0 : 0 < p) (hη : 0 ≤ η) (hpη : p ≤ 1 / 2 + η)
    (hrig : prob μ {z | ¬ RigidAt F T z} ≤ Real.exp (-(c * Fintype.card V)))
    (hdp : ∀ R : List V, R.length = r → Adm U N R → ∀ q : ℝ, p < q → q < 1 →
      prob μ {z | q * r ≤ correct (w z) z R} ≤
        100 / 99 * 2 ^ a * Real.exp (-(r * kl q p))) :
    prob μ {z | hammingDist (F (w z)) (F z) ≤ t} ≤ Real.exp (-(c * Fintype.card V)) +
      100 / 99 * 2 ^ a * Real.exp (-(r * (Real.log 2 - Real.binEntropy δ - 2 * η))) / (1 - √β) := by
  have hβ0 : 0 ≤ β := by rw [hβ]; exact div_nonneg (by positivity) (cast_sub_pos hrL).le
  obtain ⟨h1, -, h3, h4⟩ := sqrt_choice hβ0 hβ1 hr
  rw [← hδ] at h1 h4
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have key := transfer_note hμ F w hN hrL hr htT (δ := δ) (p := p) (by rw [← hβ]; exact h1)
    hδp hrig hdp
  rw [← hβ] at key
  have hb := bound_mono (K := 100 / 99 * 2 ^ a) (r := r) (by positivity)
    (kl_one_sub_ge hδ0 hδ2 hp0 (by linarith) hη hpη) h3 h4
  linarith

/-- **The linear regime** `t ≤ τ n`, non-asymptotic: with `|U| - r L ≥ (1 - ε) n` and
`(2τ/3) / (1 - ε) < δ ≤ 1/2`, `p ≤ 1/2 + η`,
`ρ ≤ e^{-c n} + (100/99) 2^a e^{-r (ln 2 - h(δ) - 2η)} / (1 - (2τ/3) / ((1 - ε) δ))`. -/
theorem transfer_linear {μ : (V → G) → ℝ} (hμ : IsProb μ) (F : (V → G) → W → Γ)
    (w : (V → G) → V → G) {U : Finset V} {N : V → Finset V} {L r T t a : ℕ}
    (hN : ∀ x, #(N x) ≤ L) (hrL : r * L < #U) (hr : 0 < r) (htT : t ≤ T)
    {τ ε δ p c η : ℝ} (hτ : 0 ≤ τ) (ht : (t : ℝ) ≤ τ * Fintype.card V)
    (hn : 0 < (1 - ε) * Fintype.card V) (hu : (1 - ε) * Fintype.card V ≤ (#U : ℝ) - r * L)
    (hτδ : 2 * τ / 3 / (1 - ε) < δ) (hδ2 : δ ≤ 1 / 2) (hδp : δ < 1 - p) (hp0 : 0 < p)
    (hη : 0 ≤ η) (hpη : p ≤ 1 / 2 + η)
    (hrig : prob μ {z | ¬ RigidAt F T z} ≤ Real.exp (-(c * Fintype.card V)))
    (hdp : ∀ R : List V, R.length = r → Adm U N R → ∀ q : ℝ, p < q → q < 1 →
      prob μ {z | q * r ≤ correct (w z) z R} ≤
        100 / 99 * 2 ^ a * Real.exp (-(r * kl q p))) :
    prob μ {z | hammingDist (F (w z)) (F z) ≤ t} ≤ Real.exp (-(c * Fintype.card V)) +
      100 / 99 * 2 ^ a * Real.exp (-(r * (Real.log 2 - Real.binEntropy δ - 2 * η))) /
        (1 - 2 * τ / 3 / (1 - ε) / δ) := by
  have hβ := beta_le_of_linear (Nat.cast_nonneg t) ht hn hu
  have he : 0 < 1 - ε := by
    by_contra h
    have hV : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    nlinarith
  have hτ' : 0 ≤ 2 * τ / 3 / (1 - ε) := by positivity
  have hδ0 : 0 < δ := lt_of_le_of_lt hτ' hτδ
  have key := transfer_note hμ F w hN hrL hr htT (δ := δ) (p := p) (lt_of_le_of_lt hβ hτδ)
    hδp hrig hdp
  have hf1 : 0 < 1 - 2 * τ / 3 / (1 - ε) / δ := by
    have := (div_lt_one hδ0).2 hτδ; linarith
  have hf2 : 1 - 2 * τ / 3 / (1 - ε) / δ ≤ 1 - 2 * t / 3 / ((#U : ℝ) - r * L) / δ := by
    have := div_le_div_of_nonneg_right hβ hδ0.le; linarith
  have hb := bound_mono (K := 100 / 99 * 2 ^ a) (r := r) (by positivity)
    (kl_one_sub_ge hδ0.le hδ2 hp0 (by linarith) hη hpη) hf1 hf2
  linarith

end Regimes

end RootSampling
