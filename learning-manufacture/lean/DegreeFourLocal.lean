import DegreeTwoLocal
import Mathlib.Logic.Function.DependsOn
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The local cores of exact AI_p(4): fixed shared letters, the claw and the support bound

Formalises the local algebra of the note on exact degree-four annihilator exclusion by
private-leaf extraction (§§0, 1, 3 and §5.1). §1: for a line with `r ≥ 1` private variables and
fixed shared letters, the product is `a₀ x₁ a₁ ⋯ x_r a_r`, and the `r`-fold alternating reset
difference in the private variables kills only constants, under `Hom(G, K) = 0`, whatever the
letters and their slots; on anchored functions it is injective, and the tensor product of these
operators over several lines with disjoint private variables is injective on functions anchored
in each output block. Group-algebra form: the augmentation ideal satisfies `I² = I` (the note's
(1)). §1 also exhibits the obstruction: for the claw `y₀ = x₁x₂x₃`, `y₁ = x₁ab`, the quotient
`y₁⁻¹y₀` does not depend on `x₁`, so the nine-variable reset kills `φ(y₁⁻¹y₀) ψ(y₂) χ(y₃)`,
although such a function can be genuinely quartic. §3 separates the claw term from the term on
its three outer lines by varying the centre after differentiating the six leaves. §0 and §5.1:
anchored decompositions exist and are unique (inclusion–exclusion), and a non-zero function of
block degree `≤ D` on `G^N` is non-zero on at least `q^{N-D}` points; for the pullback along a
ternary host map, `q^{n-12}` points at degree `4`. The module reuses `DegreeTwoLocal` (`sgn`,
`reset`, `sum_pi_bool`, `D2`, `D3`, `D2D2`, `D3D3`, `const_of_D2`, `eq_zero_of_noHom`,
`alternatingGroup_five_noHom`), `GadgetCurriculum.NoHom` and `HostMap.hostMap`.

Setting.
- `G` is a group and `K` an abelian group (a field only for the group algebra); `NoHom G K` says
  that every homomorphism `G → (K, +)` is trivial. Reset patterns follow `DegreeTwoLocal`:
  `s : Fin r → Bool`, `s i = false` resets the variable `i` to `1` (`reset s x`), with sign
  `sgn s = (−1)^{#reset}`.
- Lines. `word a x = a₀ x₀ a₁ x₁ ⋯ x_{r-1} a_r` for letters `a : Fin (r + 1) → G` and private
  variables `x : Fin r → G` (indices from `0`); `lineDiff a f x = ∑_s sgn s • f(word a (reset s x))`
  is the `r`-fold alternating reset difference of `f ∘ word a`. Every ordered product of private
  variables and fixed letters has this form (adjacent letters multiplied, missing ones `1`).
  `lineDiffHom a` is `lineDiff a` as an additive map. A ternary line in slot form is
  `tern t = t₀ t₁ t₂`, private on a set `P ⊆ {0, 1, 2}` of slots and equal to fixed letters `c`
  off `P`.
- Tensor. For operators `T i : (G → K) →+ (X i → K)`, `tensorOp T h` is their tensor product
  applied to `h : (Fin k → G) → K` (`T 0` in the first argument of the tensor product of the
  others). For `k` lines with letters `a i` and `r i` private variables each,
  `multiDiff a h x = ∑_s (∏_i sgn (s i)) • h(word (a i) (reset (s i) (x i)))_i` is the joint
  reset difference in all private variables. `h` is anchored in each output block when `h y = 0`
  as soon as some `y i = 1`.
- Group algebra. `augIdeal G K` is the `K`-span of the `g − 1` in `MonoidAlgebra K G` (the
  augmentation ideal `I`); `I * I` is the product of submodules.
- Coordinate sets. On `ι → G`: `resetSet R y` resets the coordinates in `R`;
  `diffOn S F y = ∑_{R ⊆ S} (−1)^{|R|} • F(resetSet R y)` is the reset difference in `S`
  (`sum_sgn_reset`: for `S = univ` this is the `sgn`/`reset` sum). `AnchoredOn T h`: `h y = 0`
  when some `y i = 1`, `i ∈ T`. `IsAnchoredDecomp Q h`: `Q = ∑_T h T` with `h T` depending only on
  the coordinates in `T` (Mathlib's `DependsOn`) and anchored in `T`. `comp Q T` is the explicit
  component (`keep 1 T y` keeps `y` on `T` and puts `1` elsewhere). `BlockDegLE Q D`: some
  anchored decomposition has `h T = 0` for `|T| > D`; this is block degree `≤ D`.
- Claw. Centre letters `z : Fin 3 → G`, centre output `centre σ z = z_{σ0} z_{σ1} z_{σ2}` (any
  order). Outer line `i` has leaves `w i : Fin 2 → G` and the central letter `z i` in the letter
  slot `k i`: its output is `word (Pi.mulSingle (k i) (z i)) (w i)`, which is `z u v`, `u z v` or
  `u v z` (`word_mulSingle_zero`, `_one`, `_two`). The six-leaf difference is `multiDiff` with
  `r i = 2`.
- Obstruction. Nine variables `x : Fin 9 → G`: `x₀, x₁, x₂` are the note's central `x₁, x₂, x₃`,
  then the leaves `a, b, c, d, f, g`; `clawOut x = (x₀x₁x₂, x₀x₃x₄, x₁x₅x₆, x₂x₇x₈)`.
  `obsPoly g h k y = [y₁⁻¹y₀ = g][y₂ = h][y₃ = k]` over a ring `R`.
- Hosts. `HostMap.hostMap W z j = z(W j 0) z(W j 1) z(W j 2)`, `W : Fin m → Fin 3 → Fin n`;
  counts are cardinalities of finsets, `q = Fintype.card G`.

Main results
1. Lines (§1, target (a)). `lineDiff_zero`, `lineDiff_succ` (peeling the first private
   variable); **`const_of_lineDiff_one`**: one private variable, no hypothesis, `lineDiff ≡ 0`
   forces `f` constant; **`const_of_lineDiff`**: under `NoHom G K`, for every `r ≥ 1` and all
   letters, `lineDiff a f ≡ 0` forces `f` constant; `eq_zero_of_lineDiff`,
   **`lineDiff_injective`**: injective on anchored `f` (`f 1 = 0`). `lineDiffHom`;
   `lineDiff_one_two`, `lineDiff_one_three`: with all letters `1` it is `D₂`, `D₃`.
   `word_mulSingle_zero`, `word_mulSingle_one`, `word_mulSingle_two`: one shared letter in each
   slot of a two-leaf line. Slot form: **`const_of_tern`**, `eq_zero_of_tern`, `tern_injective`:
   for every non-empty set `P` of private slots of an ordered ternary product and arbitrary fixed
   letters on the other slots, the reset difference in `P` vanishing for all private values
   forces `f` constant.
2. Group algebra (§1, (1)). `of_sub_one_mem`, `of_mul_sub_one`, `augIdeal_mul_le`;
   **`augIdeal_mul_self`**: `I² = I` under `NoHom G K`, `K` a field; **`augIdeal_pow`**:
   `I^r = I` for `r ≥ 1`.
3. Tensor (§1, target (b)). `tensorOp_zero_fun`, `tensorOp_sub`; **`tensorOp_eq_zero`**: a
   function of `k` group arguments, anchored in each, killed by the tensor product of operators
   each injective on anchored one-variable functions, is zero; `tensorOp_injective`.
   **`multiDiff_eq_tensorOp`**: the joint reset difference of several lines is the tensor
   product of their `lineDiff`; **`multiDiff_eq_zero`**, `multiDiff_injective`: for any number of
   lines, each with `r i ≥ 1` private variables and arbitrary fixed letters, the joint reset
   difference is injective on functions anchored in each output block. `multiDiff_one_D2D2`,
   `multiDiff_one_D3D3`: with letters `1` it is `D₂⊗D₂`, `D₃⊗D₃`.
4. Anchored decompositions (§0). `resetSet_empty`, `resetSet_insert`, `diffOn_empty`,
   `diffOn_zero`, `diffOn_insert`, `diffOn_singleton`, `diffOn_add`, `diffOn_sub`, `diffOn_sum`;
   `diffOn_eq_zero_of_pair`, **`diffOn_eq_zero_of_indep`** (a function not depending on a
   coordinate of `S` is killed), `diffOn_eq_zero_of_eq_one`, `diffOn_of_anchoredOn`;
   `sum_sgn_reset`. `sum_diffOn_keep` (inclusion–exclusion), `comp_sum`,
   `comp_eq_zero_of_dependsOn`, `diffOn_decomp` (the reset difference in a maximal support `S`
   is the component on `S`), `top_eq_diffOn`, `isAnchoredDecomp_comp`,
   `comp_eq_of_isAnchoredDecomp`; **`existsUnique_anchoredDecomp`**: every `Q` has exactly one
   anchored decomposition, in every characteristic; `blockDegLE_iff`.
5. The claw (§3, target (c)). **`separation`**: `h 1 = 0` and `h g + l = 0` for all `g` give
   `l = 0` and `h = 0`; `centre_mulSingle` (every letter is a centre output);
   **`claw`**: if `h(g, y₁, y₂, y₃) + l(y₁, y₂, y₃)`, anchored in the outer coordinates with `h`
   anchored in `g`, has zero six-leaf reset difference for all central letters and leaves, with
   the central letters in arbitrary slots of the outer lines and in any order in the centre, then
   `h = 0` and `l = 0`.
6. The obstruction (§1, target (d)). **`clawOut_ratio`**: `y₁⁻¹y₀ = (x₃x₄)⁻¹(x₁x₂)`;
   `clawOut_ratio_update`: it does not depend on `x₀`; **`nine_reset_eq_zero`**: the
   nine-variable reset difference of `Φ(y₁⁻¹y₀, y₂, y₃) ∘ clawOut` is zero for every `Φ`;
   `nine_reset_product` (the products `φ ψ χ`), `nine_reset_obsPoly`. Genuinely quartic:
   `diffOn_obsPoly`, `comp_univ_obsPoly`: the anchored quartic component of `obsPoly g h k` is
   `1` at `(ug, u, h, k)` for `g, h, k, u ≠ 1`, `u⁻¹ ≠ g`; **`not_blockDegLE_obsPoly`**: it is
   not of block degree `≤ 3`; `exists_ne_one_ne_inv` (such `u` exist when `|G| ≥ 3`).
7. The support bound (§5.1, target (e)). **`exists_completion`**: for an anchored decomposition
   whose non-zero component on `S` has no non-zero component on a strict superset, every
   assignment off `S` has an assignment on `S` where `Q ≠ 0`; `exists_max_component`,
   **`exists_ne_zero_of_blockDegLE`**; `card_le_card_ne_zero`; **`pow_le_card_ne_zero`**:
   `q^N ≤ q^D · #{Q ≠ 0}` for `Q ≠ 0` of block degree `≤ D`, i.e. `Pr[Q ≠ 0] ≥ q^{-D}`.
   Pullback: `dependsOn_hostMap`, `card_scope_le`; **`blockDegLE_hostMap`**: block degree `≤ d`
   on the outputs gives block degree `≤ 3d` on the hidden letters; **`pow_le_card_pullback`**:
   `q^n ≤ q^{3d} · #{z | Q(F_H z) ≠ 0}` when the pullback is non-zero; **`eq_zero_of_rare`**:
   given exact AI at degree `4` (hypothesis), `Q` of block degree `≤ 4` with
   `q^{12} · #{z | Q(F_H z) ≠ 0} < q^n` is zero (the note's `R-AI_p(4, ε₀)` for `ε₀ < q^{-12}`).
8. `A₅`. `const_of_lineDiff_A5`, `const_of_tern_A5`, `multiDiff_eq_zero_A5`, `claw_A5` for every
   abelian group `K`; `card_A5`; **`obstruction_A5`**: for `g, h, k ≠ 1` in `A₅` and every
   non-trivial ring, `obsPoly g h k` is not of block degree `≤ 3` but the nine-variable reset of
   its pullback along the claw vanishes identically.

Comparison with the note
- (1) is `augIdeal_mul_self` with the note's proof (`g ↦ g − 1` modulo `I²` is a homomorphism,
  tested against a linear form vanishing on `I²`, which exists because every quotient of a
  vector space is free; no finite dimension is used). The note's span statement for the
  elements (2) is not formalised inside the group algebra; its dual form on functions,
  `const_of_lineDiff`, is proved directly for every abelian group `K`: the `r`-fold difference
  of `f` with first letter `a₀` is the `(r − 1)`-fold difference of
  `v ↦ f(a₀ x v) − f(a₀ v)`, which by induction is constant in `v`, i.e. `D₂` of `u ↦ f(a₀ u)`
  vanishes, and `const_of_D2` applies. The case `r = 1` needs no hypothesis.
- Lines are stated in the normal form `a₀ x₁ a₁ ⋯ x_r a_r` for every `r`, which covers every
  placement of the fixed letters in a product of any length; `const_of_tern` is the ternary
  statement in slot form (all seven non-empty private slot sets), reduced case by case.
- The tensor statement is for any number `k` of lines, not only up to four. The disjointness of
  the private variables is built in (the variables of the lines are separate coordinates); the
  fixed letters are arbitrary and may coincide between lines. The abstract
  `tensorOp_eq_zero` needs only additive operators injective on anchored functions.
- The claw statement quantifies over the slots `k i` of the central letters in the outer lines
  and the order `σ` in the centre. The note's extra parameters (outputs independent of the
  claw's hidden variables) are not built in: the statement holds for all `h, l` and applies
  pointwise in such parameters.
- The obstruction is stated for every `Φ(y₁⁻¹y₀, y₂, y₃)`; that it can be genuinely quartic is
  shown for the note's checker function `[y₁⁻¹y₀ = g][y₂ = h][y₃ = k]` (a witness point needs
  `|G| ≥ 3`). The checker's six-leaf value `−1` is not formalised.
- Block degree is defined through anchored decompositions over a finite index type (the note's
  `G^m`); existence and uniqueness are proved here rather than assumed. In §5.1 the component of
  maximal support is chosen of maximal cardinality, which implies that no strict superset
  carries a non-zero component; the bound is stated as `q^N ≤ q^D · #{Q ≠ 0}`. The step from
  Theorem 3 to `Pr ≥ q^{-12}` is `pow_le_card_pullback` with the non-vanishing of the pullback
  as a hypothesis, and `R-AI_p(4, ε₀)` is `eq_zero_of_rare` with exact AI as a hypothesis.
- No statement of the note had to be corrected.

Not formalised
- Lemma 2 (small forest cover) and the forest and cycle combinatorics of §2, including the
  checker's enumeration of shapes; no clean bounded encoding was found.
- Theorem 3 (the induction on the degree, the stabilisation of local supports in Γ-balls, the
  grouping of terms and hypothesis (U)); it enters §5.1 only as the hypotheses of
  `pow_le_card_pullback` and `eq_zero_of_rare`.
- Corollary 4 (random hosts, cycle counts, uniformity), the rank certificates of the checker
  and the numerical value of `q^{-12}` for `A₅`.

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only.
-/

namespace DegreeFourLocal

open GadgetCurriculum DegreeTwoLocal Finset

/-! ## Part 1. One line with fixed shared letters -/

section Line

variable {G : Type*} [Group G] {K : Type*} [AddCommGroup K]

/-- The ordered product `a₀ x₀ a₁ x₁ ⋯ x_{r-1} a_r` of `r` private variables `x` interleaved with
fixed letters `a`. -/
def word : {r : ℕ} → (Fin (r + 1) → G) → (Fin r → G) → G
  | 0, a, _ => a 0
  | _ + 1, a, x => a 0 * x 0 * word (Fin.tail a) (Fin.tail x)

/-- The `r`-fold alternating reset difference of `f ∘ word a` in the private variables: the sum
over reset patterns `s` of `sgn s • f(word a (reset s x))`. -/
def lineDiff {r : ℕ} (a : Fin (r + 1) → G) (f : G → K) (x : Fin r → G) : K :=
  ∑ s : Fin r → Bool, sgn s • f (word a (reset s x))

/-- With no private variable, `lineDiff` evaluates `f` at the letter. -/
theorem lineDiff_zero (a : Fin 1 → G) (f : G → K) (x : Fin 0 → G) :
    lineDiff a f x = f (a 0) := by
  rw [lineDiff, sum_pi_bool_zero]
  simp [sgn, word]

/-- Peeling the first private variable: the `(r + 1)`-fold difference of `f` is the `r`-fold
difference, with the remaining letters, of `v ↦ f(a₀ x₀ v) − f(a₀ v)`. -/
theorem lineDiff_succ {r : ℕ} (a : Fin (r + 2) → G) (f : G → K) (x : Fin (r + 1) → G) :
    lineDiff a f x =
      lineDiff (Fin.tail a) (fun v => f (a 0 * x 0 * v) - f (a 0 * v)) (Fin.tail x) := by
  rw [lineDiff, lineDiff, sum_pi_bool]
  refine Finset.sum_congr rfl fun s _ => ?_
  have ht : ∀ b, Fin.tail (reset (Matrix.vecCons b s) x) = reset s (Fin.tail x) := fun b => by
    funext i; simp [reset, Fin.tail]
  simp only [word, ht]
  simp [sgn, Fin.prod_univ_succ, reset, smul_sub]
  abel

/-- **One private variable.** With no hypothesis on `G`, `f(a₀ x a₁) − f(a₀ a₁) = 0` for all `x`
forces `f` to be constant. -/
theorem const_of_lineDiff_one (a : Fin 2 → G) {f : G → K} (hf : ∀ x, lineDiff a f x = 0)
    (g : G) : f g = f 1 := by
  have e : ∀ u, f (a 0 * u * a 1) = f (a 0 * a 1) := fun u => by
    have := hf ![u]
    rw [lineDiff_succ, lineDiff_zero] at this
    simpa [Fin.tail, sub_eq_zero] using this
  have e1 := e ((a 0)⁻¹ * g * (a 1)⁻¹)
  have e2 := e ((a 0)⁻¹ * (a 1)⁻¹)
  simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel, mul_one] at e1 e2
  rw [e1, ← e2]

/-- `const_of_lineDiff` for `r + 1 ≥ 1` private variables, by induction on `r`. -/
theorem const_of_lineDiff_add_one (hG : NoHom G K) {r : ℕ} (a : Fin (r + 2) → G) {f : G → K}
    (hf : ∀ x, lineDiff a f x = 0) (g : G) : f g = f 1 := by
  induction r generalizing f g with
  | zero => exact const_of_lineDiff_one a hf g
  | succ r ih =>
    -- `v ↦ f(a₀ y v) − f(a₀ v)` has zero difference with the remaining letters, so is constant
    have hF : ∀ y v, f (a 0 * y * v) - f (a 0 * v) = f (a 0 * y) - f (a 0) := fun y v => by
      have := ih (Fin.tail a) (f := fun v => f (a 0 * y * v) - f (a 0 * v)) (fun x' => by
        have := hf (Fin.cons y x')
        rwa [lineDiff_succ, Fin.cons_zero, Fin.tail_cons] at this) v
      simpa using this
    -- so `D₂` of `u ↦ f(a₀ u)` vanishes
    have hc := const_of_D2 hG (f := fun u => f (a 0 * u)) (fun y v => by
      have := hF y v
      simp only [D2, mul_one, ← mul_assoc]
      linear_combination (norm := abel) this)
    have e1 := hc ((a 0)⁻¹ * g)
    have e2 := hc (a 0)⁻¹
    simp only [mul_inv_cancel_left, mul_inv_cancel] at e1 e2
    rw [e1, ← e2]

/-- **The local lemma of §1.** Under `NoHom G K`, for every `r ≥ 1` and all fixed letters, the
`r`-fold reset difference of `f(a₀ x₁ a₁ ⋯ x_r a_r)` vanishing for all private values forces `f`
to be constant. -/
theorem const_of_lineDiff (hG : NoHom G K) {r : ℕ} (hr : r ≠ 0) (a : Fin (r + 1) → G)
    {f : G → K} (hf : ∀ x, lineDiff a f x = 0) (g : G) : f g = f 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  exact const_of_lineDiff_add_one hG a hf g

/-- `lineDiff a` as an additive map from functions on `G` to functions of the private
variables. -/
def lineDiffHom {r : ℕ} (a : Fin (r + 1) → G) : (G → K) →+ ((Fin r → G) → K) where
  toFun := lineDiff a
  map_zero' := by funext x; simp [lineDiff]
  map_add' f f' := by funext x; simp [lineDiff, smul_add, sum_add_distrib]

theorem lineDiffHom_apply {r : ℕ} (a : Fin (r + 1) → G) (f : G → K) :
    lineDiffHom a f = lineDiff a f := rfl

/-- Kernel form: an anchored `f` (`f 1 = 0`) with `lineDiff a f ≡ 0` is zero. -/
theorem eq_zero_of_lineDiff (hG : NoHom G K) {r : ℕ} (hr : r ≠ 0) (a : Fin (r + 1) → G)
    {f : G → K} (h1 : f 1 = 0) (hf : ∀ x, lineDiff a f x = 0) : f = 0 := by
  funext g
  rw [Pi.zero_apply, const_of_lineDiff hG hr a hf g, h1]

/-- **Injectivity on anchored functions.** Under `NoHom G K` and `r ≥ 1`, `lineDiff a` is
injective on the functions with `f 1 = 0`, for every choice of the fixed letters. -/
theorem lineDiff_injective (hG : NoHom G K) {r : ℕ} (hr : r ≠ 0) (a : Fin (r + 1) → G)
    {f f' : G → K} (h1 : f 1 = 0) (h1' : f' 1 = 0)
    (hf : ∀ x, lineDiff a f x = lineDiff a f' x) : f = f' := by
  have := eq_zero_of_lineDiff hG hr a (f := f - f') (by simp [h1, h1']) fun x => by
    rw [← lineDiffHom_apply, map_sub, Pi.sub_apply, lineDiffHom_apply, lineDiffHom_apply, hf,
      sub_self]
  exact sub_eq_zero.1 this

/-- With all letters `1`, two private variables give `D₂`. -/
theorem lineDiff_one_two (f : G → K) (x : Fin 2 → G) : lineDiff 1 f x = D2 f (x 0) (x 1) := by
  rw [lineDiff_succ, lineDiff_succ, lineDiff_zero]
  simp [D2, Fin.tail]
  abel

/-- With all letters `1`, three private variables give `D₃`. -/
theorem lineDiff_one_three (f : G → K) (x : Fin 3 → G) :
    lineDiff 1 f x = D3 f (x 0) (x 1) (x 2) := by
  rw [lineDiff_succ, lineDiff_succ, lineDiff_succ, lineDiff_zero]
  simp [D3, Fin.tail, mul_assoc]
  abel

/-- A shared letter before the two leaves: `c u v`. -/
theorem word_mulSingle_zero (c : G) (x : Fin 2 → G) :
    word (Pi.mulSingle 0 c) x = c * x 0 * x 1 := by
  simp [word, Fin.tail, mul_assoc]

/-- A shared letter between the two leaves: `u c v`. -/
theorem word_mulSingle_one (c : G) (x : Fin 2 → G) :
    word (Pi.mulSingle 1 c) x = x 0 * c * x 1 := by
  simp [word, Fin.tail, mul_assoc]

/-- A shared letter after the two leaves: `u v c`. -/
theorem word_mulSingle_two (c : G) (x : Fin 2 → G) :
    word (Pi.mulSingle 2 c) x = x 0 * x 1 * c := by
  simp [word, Fin.tail, mul_assoc]

end Line

/-! ## Part 2. The group algebra: `I² = I` -/

section GroupAlgebra

variable {G : Type*} [Group G] {K : Type*} [Field K]

/-- The augmentation ideal `I` of `K[G]`: the `K`-span of the elements `g − 1`. -/
noncomputable def augIdeal (G K : Type*) [Group G] [Field K] : Submodule K (MonoidAlgebra K G) :=
  Submodule.span K (Set.range fun g : G => MonoidAlgebra.of K G g - 1)

theorem of_sub_one_mem (g : G) : MonoidAlgebra.of K G g - 1 ∈ augIdeal G K :=
  Submodule.subset_span ⟨g, rfl⟩

/-- `gh − 1 = (g − 1)(h − 1) + (g − 1) + (h − 1)`. -/
theorem of_mul_sub_one (g h : G) :
    MonoidAlgebra.of K G (g * h) - 1 =
      (MonoidAlgebra.of K G g - 1) * (MonoidAlgebra.of K G h - 1) +
        (MonoidAlgebra.of K G g - 1) + (MonoidAlgebra.of K G h - 1) := by
  simp only [map_mul, mul_sub, sub_mul, one_mul, mul_one]
  abel

/-- `I² ⊆ I`. -/
theorem augIdeal_mul_le : augIdeal G K * augIdeal G K ≤ augIdeal G K := by
  rw [augIdeal, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨h, rfl⟩, rfl⟩
  dsimp only
  have e := of_mul_sub_one (K := K) g h
  rw [← sub_eq_iff_eq_add, ← sub_eq_iff_eq_add] at e
  rw [← e]
  exact sub_mem (sub_mem (of_sub_one_mem _) (of_sub_one_mem _)) (of_sub_one_mem _)

/-- **(1): `I² = I`.** Under `NoHom G K`: otherwise some `g − 1` lies outside `I²`, a linear form
vanishing on `I²` but not on `g − 1` exists, and `h ↦ λ(h − 1)` is a non-zero homomorphism
`G → K`. -/
theorem augIdeal_mul_self (hG : NoHom G K) : augIdeal G K * augIdeal G K = augIdeal G K := by
  refine le_antisymm augIdeal_mul_le ?_
  refine Submodule.span_le.2 ?_
  rintro _ ⟨g, rfl⟩
  by_contra hg
  obtain ⟨f, hf, hJ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hg inferInstance
  have hJ' : ∀ x ∈ augIdeal G K * augIdeal G K, f x = 0 := fun x hx => by
    have : f x ∈ (augIdeal G K * augIdeal G K).map f := Submodule.mem_map_of_mem hx
    rwa [hJ, Submodule.mem_bot] at this
  refine hf (eq_zero_of_noHom hG (χ := fun h => f (MonoidAlgebra.of K G h - 1)) (fun x y => ?_) g)
  show f (MonoidAlgebra.of K G (x * y) - 1) =
    f (MonoidAlgebra.of K G x - 1) + f (MonoidAlgebra.of K G y - 1)
  rw [of_mul_sub_one, map_add, map_add,
    hJ' _ (Submodule.mul_mem_mul (of_sub_one_mem x) (of_sub_one_mem y)), zero_add]

/-- **`I^r = I` for every `r ≥ 1`.** -/
theorem augIdeal_pow (hG : NoHom G K) {r : ℕ} (hr : r ≠ 0) : augIdeal G K ^ r = augIdeal G K := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  induction r with
  | zero => exact pow_one _
  | succ r ih => rw [pow_succ, ih (Nat.succ_ne_zero r), augIdeal_mul_self hG]

end GroupAlgebra

/-! ## Part 3. Tensor products over several lines -/

section Tensor

universe w

variable {G : Type*} {K : Type*} [AddCommGroup K]

/-- The tensor product of operators `T i : (G → K) →+ (X i → K)` applied to a function of `k`
group arguments: `T 0` in the first argument of the tensor product of the others. -/
def tensorOp : ∀ {k : ℕ} {X : Fin k → Type w}, (∀ i, (G → K) →+ (X i → K)) →
    ((Fin k → G) → K) → (∀ i, X i) → K
  | 0, _, _, h, _ => h ![]
  | _ + 1, _, T, h, x =>
    T 0 (fun u => tensorOp (fun i => T i.succ) (fun y => h (Fin.cons u y)) (Fin.tail x)) (x 0)

theorem tensorOp_zero_fun {k : ℕ} {X : Fin k → Type w} (T : ∀ i, (G → K) →+ (X i → K))
    (x : ∀ i, X i) : tensorOp T 0 x = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tensorOp]
    have : (fun u => tensorOp (fun i => T i.succ)
        (fun y => (0 : (Fin (k + 1) → G) → K) (Fin.cons u y)) (Fin.tail x)) = 0 :=
      funext fun u => ih _ _
    rw [this, map_zero]
    rfl

theorem tensorOp_sub {k : ℕ} {X : Fin k → Type w} (T : ∀ i, (G → K) →+ (X i → K))
    (h h' : (Fin k → G) → K) (x : ∀ i, X i) :
    tensorOp T (h - h') x = tensorOp T h x - tensorOp T h' x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tensorOp, tensorOp, tensorOp, ← Pi.sub_apply, ← map_sub]
    refine congrFun (congrArg (T 0) (funext fun u => ?_)) (x 0)
    exact ih _ (fun y => h (Fin.cons u y)) (fun y => h' (Fin.cons u y)) _

/-- **Tensor injectivity, abstract form.** If every `T i` is injective on anchored functions of
one variable, a function of `k` group arguments that is anchored in each argument and killed by
the tensor product of the `T i` is zero. -/
theorem tensorOp_eq_zero [One G] {k : ℕ} {X : Fin k → Type w} {T : ∀ i, (G → K) →+ (X i → K)}
    (hT : ∀ i (f : G → K), f 1 = 0 → T i f = 0 → f = 0) {h : (Fin k → G) → K}
    (ha : ∀ (y : Fin k → G) i, y i = 1 → h y = 0) (hz : ∀ x, tensorOp T h x = 0) : h = 0 := by
  induction k with
  | zero =>
    funext y
    have := hz fun i => i.elim0
    rwa [Subsingleton.elim y ![]]
  | succ k ih =>
    -- for fixed values of the other operators, the function of the first argument is anchored
    -- and killed by `T 0`, hence zero
    have hφ : ∀ x' : ∀ i : Fin k, X i.succ,
        (fun u => tensorOp (fun i => T i.succ) (fun y => h (Fin.cons u y)) x') = 0 := fun x' =>
      hT 0 _ (by
        have : (fun y => h (Fin.cons 1 y)) = 0 := funext fun y => ha _ 0 (by simp)
        simp only [this, tensorOp_zero_fun]) (funext fun x₀ => by
          have := hz (Fin.cons x₀ x')
          rw [tensorOp] at this
          simpa using this)
    have hu : ∀ u, (fun y => h (Fin.cons u y)) = 0 := fun u =>
      ih (T := fun i => T i.succ) (fun i => hT i.succ) (fun y i hy => ha _ i.succ (by simpa))
        (fun x' => congrFun (hφ x') u)
    funext y
    rw [← Fin.cons_self_tail y]
    exact congrFun (hu (y 0)) (Fin.tail y)

/-- The tensor product is injective on functions anchored in each argument. -/
theorem tensorOp_injective [One G] {k : ℕ} {X : Fin k → Type w}
    {T : ∀ i, (G → K) →+ (X i → K)} (hT : ∀ i (f : G → K), f 1 = 0 → T i f = 0 → f = 0)
    {h h' : (Fin k → G) → K} (ha : ∀ (y : Fin k → G) i, y i = 1 → h y = 0)
    (ha' : ∀ (y : Fin k → G) i, y i = 1 → h' y = 0)
    (hz : ∀ x, tensorOp T h x = tensorOp T h' x) : h = h' :=
  sub_eq_zero.1 <| tensorOp_eq_zero hT (fun y i hy => by simp [ha y i hy, ha' y i hy])
    fun x => by rw [tensorOp_sub, hz, sub_self]

end Tensor

section Lines

variable {G : Type*} [Group G] {K : Type*} [AddCommGroup K]

/-- The joint reset difference of `h` over `k` lines: line `i` has letters `a i` and private
variables `x i`, and the sum runs over all reset patterns of all private variables, with sign
`(−1)^{#reset}`. -/
def multiDiff {k : ℕ} {r : Fin k → ℕ} (a : ∀ i, Fin (r i + 1) → G) (h : (Fin k → G) → K)
    (x : ∀ i, Fin (r i) → G) : K :=
  ∑ s : (∀ i, Fin (r i) → Bool), (∏ i, sgn (s i)) • h fun i => word (a i) (reset (s i) (x i))

/-- **The joint reset difference is the tensor product of the line operators.** -/
theorem multiDiff_eq_tensorOp {k : ℕ} {r : Fin k → ℕ} (a : ∀ i, Fin (r i + 1) → G)
    (h : (Fin k → G) → K) (x : ∀ i, Fin (r i) → G) :
    multiDiff a h x = tensorOp (fun i => lineDiffHom (a i)) h x := by
  induction k with
  | zero =>
    rw [multiDiff, Fintype.sum_unique, tensorOp]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_smul]
    congr 1
    exact Subsingleton.elim _ _
  | succ k ih =>
    rw [multiDiff, ← (Fin.consEquiv fun i => Fin (r i) → Bool).sum_comp, Fintype.sum_prod_type,
      tensorOp, lineDiffHom_apply, lineDiff]
    refine Finset.sum_congr rfl fun s₀ _ => ?_
    rw [← ih (r := fun i => r i.succ) (fun i => a i.succ), multiDiff, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    have e : (fun i => word (a i) (reset ((Fin.consEquiv fun i => Fin (r i) → Bool) (s₀, s') i)
        (x i))) = Fin.cons (word (a 0) (reset s₀ (x 0)))
          (fun i => word (a i.succ) (reset (s' i) (Fin.tail x i))) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail]
    rw [e, Fin.prod_univ_succ, mul_smul]
    simp

/-- **Tensor injectivity (§1).** Under `NoHom G K`, for `k` lines with disjoint private
variables, `r i ≥ 1` each, and arbitrary fixed letters, a function anchored in each output
block whose joint reset difference vanishes is zero. -/
theorem multiDiff_eq_zero (hG : NoHom G K) {k : ℕ} {r : Fin k → ℕ} (hr : ∀ i, r i ≠ 0)
    (a : ∀ i, Fin (r i + 1) → G) {h : (Fin k → G) → K}
    (ha : ∀ (y : Fin k → G) i, y i = 1 → h y = 0) (hz : ∀ x, multiDiff a h x = 0) : h = 0 :=
  tensorOp_eq_zero (fun i f h1 hf => eq_zero_of_lineDiff hG (hr i) (a i) h1 fun x =>
      congrFun hf x) ha
    fun x => by rw [← multiDiff_eq_tensorOp, hz]

/-- The joint reset difference is injective on functions anchored in each output block. -/
theorem multiDiff_injective (hG : NoHom G K) {k : ℕ} {r : Fin k → ℕ} (hr : ∀ i, r i ≠ 0)
    (a : ∀ i, Fin (r i + 1) → G) {h h' : (Fin k → G) → K}
    (ha : ∀ (y : Fin k → G) i, y i = 1 → h y = 0)
    (ha' : ∀ (y : Fin k → G) i, y i = 1 → h' y = 0)
    (hz : ∀ x, multiDiff a h x = multiDiff a h' x) : h = h' :=
  tensorOp_injective (fun i f h1 hf => eq_zero_of_lineDiff hG (hr i) (a i) h1 fun x =>
      congrFun hf x) ha ha'
    fun x => by rw [← multiDiff_eq_tensorOp, ← multiDiff_eq_tensorOp, hz]

/-- With letters `1`, two lines of three private variables give `D₃⊗D₃`. -/
theorem multiDiff_one_D3D3 (h : G → G → K) (x : Fin 6 → G) :
    multiDiff (r := fun _ => 3) (fun _ => 1) (fun y => h (y 0) (y 1))
      ![![x 0, x 1, x 2], ![x 3, x 4, x 5]] = D3D3 h x := by
  rw [multiDiff_eq_tensorOp, D3D3_eq, tensorOp, lineDiffHom_apply, lineDiff_one_three]
  congr 1
  funext u
  rw [tensorOp, lineDiffHom_apply, lineDiff_one_three]
  rfl

/-- With letters `1`, two lines of two private variables give `D₂⊗D₂`. -/
theorem multiDiff_one_D2D2 (h : G → G → K) (x : Fin 4 → G) :
    multiDiff (r := fun _ => 2) (fun _ => 1) (fun y => h (y 0) (y 1))
      ![![x 0, x 1], ![x 2, x 3]] = D2D2 h x := by
  rw [multiDiff_eq_tensorOp, D2D2_eq, tensorOp, lineDiffHom_apply, lineDiff_one_two]
  congr 1
  funext u
  rw [tensorOp, lineDiffHom_apply, lineDiff_one_two]
  rfl

end Lines

/-! ## Part 4. Resets on coordinate sets and anchored decompositions -/

section Subsets

variable {ι : Type*} [DecidableEq ι] {G : Type*} [Group G] {K : Type*} [AddCommGroup K]

/-- `y` with the coordinates in `R` reset to `1`. -/
def resetSet (R : Finset ι) (y : ι → G) : ι → G := fun i => if i ∈ R then 1 else y i

/-- The alternating reset difference of `F` in the coordinates of `S`. -/
def diffOn (S : Finset ι) (F : (ι → G) → K) (y : ι → G) : K :=
  ∑ R ∈ S.powerset, (-1 : ℤ) ^ #R • F (resetSet R y)

theorem resetSet_empty (y : ι → G) : resetSet ∅ y = y := by
  funext i; simp [resetSet]

theorem resetSet_insert (i : ι) (R : Finset ι) (y : ι → G) :
    resetSet (insert i R) y = Function.update (resetSet R y) i 1 := by
  funext j; by_cases h : j = i <;> simp [resetSet, h]

theorem diffOn_empty (F : (ι → G) → K) (y : ι → G) : diffOn ∅ F y = F y := by
  simp [diffOn, resetSet_empty]

theorem diffOn_zero (S : Finset ι) (y : ι → G) : diffOn S (0 : (ι → G) → K) y = 0 := by
  simp [diffOn]

/-- One more coordinate: `diffOn (insert i S) F y = diffOn S F y − diffOn S F (y, yᵢ := 1)`. -/
theorem diffOn_insert {S : Finset ι} {i : ι} (hi : i ∉ S) (F : (ι → G) → K) (y : ι → G) :
    diffOn (insert i S) F y = diffOn S F y - diffOn S F (Function.update y i 1) := by
  rw [diffOn, sum_powerset_insert hi, diffOn, diffOn, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun R hR => ?_
  have hiR : i ∉ R := fun h => hi (mem_powerset.1 hR h)
  have e : resetSet (insert i R) y = resetSet R (Function.update y i 1) := by
    funext j; by_cases h : j = i <;> simp [resetSet, h, hiR]
  rw [e, card_insert_of_notMem hiR, pow_succ, mul_neg_one, neg_smul]

theorem diffOn_singleton (i : ι) (F : (ι → G) → K) (y : ι → G) :
    diffOn {i} F y = F y - F (Function.update y i 1) := by
  rw [← insert_empty_eq, diffOn_insert (notMem_empty i), diffOn_empty, diffOn_empty]

theorem diffOn_add (S : Finset ι) (F F' : (ι → G) → K) (y : ι → G) :
    diffOn S (F + F') y = diffOn S F y + diffOn S F' y := by
  simp [diffOn, smul_add, sum_add_distrib]

theorem diffOn_sub (S : Finset ι) (F F' : (ι → G) → K) (y : ι → G) :
    diffOn S (F - F') y = diffOn S F y - diffOn S F' y := by
  simp [diffOn, smul_sub, sum_sub_distrib]

theorem diffOn_sum {α : Type*} (s : Finset α) (S : Finset ι) (h : α → (ι → G) → K)
    (y : ι → G) : diffOn S (fun z => ∑ T ∈ s, h T z) y = ∑ T ∈ s, diffOn S (h T) y := by
  simp only [diffOn, smul_sum]
  exact sum_comm

/-- Pairing the reset sets with and without `i ∈ S`: if adding `i` never changes the value, the
reset difference in `S` vanishes. -/
theorem diffOn_eq_zero_of_pair {S : Finset ι} {i : ι} (hi : i ∈ S) {F : (ι → G) → K}
    {y : ι → G} (hF : ∀ R ⊆ S.erase i, F (resetSet (insert i R) y) = F (resetSet R y)) :
    diffOn S F y = 0 := by
  rw [← insert_erase hi, diffOn_insert (notMem_erase i S), sub_eq_zero, diffOn, diffOn]
  refine sum_congr rfl fun R hR => ?_
  have hiR : i ∉ R := fun h => notMem_erase i S (mem_powerset.1 hR h)
  have e : resetSet R (Function.update y i 1) = resetSet (insert i R) y := by
    funext j; by_cases h : j = i <;> simp [resetSet, h, hiR]
  rw [e, hF R (mem_powerset.1 hR)]

/-- **A function not depending on a coordinate of `S` is killed by the reset difference in
`S`.** -/
theorem diffOn_eq_zero_of_indep {S : Finset ι} {i : ι} (hi : i ∈ S) {F : (ι → G) → K}
    (hF : ∀ (z : ι → G) u, F (Function.update z i u) = F z) (y : ι → G) : diffOn S F y = 0 :=
  diffOn_eq_zero_of_pair hi fun R _ => by rw [resetSet_insert, hF]

/-- The reset difference in `S` vanishes at points with a coordinate of `S` equal to `1`. -/
theorem diffOn_eq_zero_of_eq_one {S : Finset ι} {i : ι} (hi : i ∈ S) (F : (ι → G) → K)
    {y : ι → G} (hy : y i = 1) : diffOn S F y = 0 :=
  diffOn_eq_zero_of_pair hi fun R _ => by
    rw [resetSet_insert, Function.update_eq_self_iff.2 (by simp [resetSet, hy])]

/-- `h` is anchored in `T`: it vanishes as soon as a coordinate in `T` equals `1`. -/
def AnchoredOn (T : Finset ι) (h : (ι → G) → K) : Prop := ∀ y, ∀ i ∈ T, y i = 1 → h y = 0

/-- On a function anchored in `S` the reset difference in `S` is the identity. -/
theorem diffOn_of_anchoredOn {S : Finset ι} {F : (ι → G) → K} (hF : AnchoredOn S F)
    (y : ι → G) : diffOn S F y = F y := by
  rw [diffOn, sum_eq_single ∅]
  · simp [resetSet_empty]
  · intro R hR hne
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hne
    rw [hF _ i (mem_powerset.1 hR hi) (by simp [resetSet, hi]), smul_zero]
  · intro h
    exact absurd (empty_mem_powerset S) h

/-- The sum over reset patterns `s : Fin n → Bool` (the convention of `DegreeTwoLocal`) is the
reset difference in all coordinates. -/
theorem sum_sgn_reset {n : ℕ} (F : (Fin n → G) → K) (y : Fin n → G) :
    ∑ s : Fin n → Bool, sgn s • F (reset s y) = diffOn univ F y := by
  rw [diffOn, powerset_univ]
  refine sum_nbij' (fun s => univ.filter fun i => s i = false) (fun R i => decide (i ∉ R))
    (by simp) (by simp) (fun s _ => ?_) (fun R _ => ?_) (fun s _ => ?_)
  · funext i; cases h : s i <;> simp [h]
  · ext i; simp
  · rw [sgn_eq]
    congr 2
    funext i
    cases h : s i <;> simp [reset, resetSet, h]

/-- `y` on `T`, the base point `b` elsewhere. -/
def keep (b : ι → G) (T : Finset ι) (y : ι → G) : ι → G := fun i => if i ∈ T then y i else b i

/-- Inclusion–exclusion: for a base point equal to `1` on `S`, the components on the subsets of
`S` sum to the value at `keep b S y`. -/
theorem sum_diffOn_keep (F : (ι → G) → K) (y : ι → G) (S : Finset ι) :
    ∀ b : ι → G, (∀ i ∈ S, b i = 1) →
      ∑ T ∈ S.powerset, diffOn T F (keep b T y) = F (keep b S y) := by
  induction S using Finset.induction_on with
  | empty => intro b _; simp [diffOn_empty]
  | insert i S hi ih =>
    intro b hb
    have hbS : ∀ j ∈ S, b j = 1 := fun j hj => hb j (mem_insert_of_mem hj)
    have hb' : ∀ j ∈ S, Function.update b i (y i) j = 1 := fun j hj => by
      rw [Function.update_of_ne (by rintro rfl; exact hi hj)]
      exact hbS j hj
    have e1 : ∀ T ∈ S.powerset, diffOn (insert i T) F (keep b (insert i T) y) =
        diffOn T F (keep (Function.update b i (y i)) T y) - diffOn T F (keep b T y) := by
      intro T hT
      have hiT : i ∉ T := fun h => hi (mem_powerset.1 hT h)
      have k1 : keep b (insert i T) y = keep (Function.update b i (y i)) T y := by
        funext j; by_cases h : j = i <;> simp [keep, h, hiT]
      have k2 : Function.update (keep (Function.update b i (y i)) T y) i 1 = keep b T y := by
        funext j; by_cases h : j = i <;> simp [keep, h, hiT, hb i (mem_insert_self i S)]
      rw [diffOn_insert hiT, k1, k2]
    rw [sum_powerset_insert hi, sum_congr rfl e1, sum_sub_distrib, ih _ hb', ih b hbS]
    have e2 : keep (Function.update b i (y i)) S y = keep b (insert i S) y := by
      funext j; by_cases h : j = i <;> simp [keep, h, hi]
    rw [e2]
    abel

/-- The anchored component of `F` on `T`: the reset difference in `T` at `y` restricted to `T`
(the other coordinates set to `1`). -/
def comp (F : (ι → G) → K) (T : Finset ι) (y : ι → G) : K := diffOn T F (keep 1 T y)

theorem comp_sum {α : Type*} (s : Finset α) (F : α → (ι → G) → K) (T : Finset ι) (y : ι → G) :
    comp (fun z => ∑ a ∈ s, F a z) T y = ∑ a ∈ s, comp (F a) T y :=
  diffOn_sum s T F _

/-- A function depending only on `U` has no component outside the subsets of `U`. -/
theorem comp_eq_zero_of_dependsOn {F : (ι → G) → K} {U : Finset ι}
    (hF : DependsOn F (U : Set ι)) {T : Finset ι} (hT : ¬ T ⊆ U) : comp F T = 0 := by
  funext y
  obtain ⟨i, hiT, hiU⟩ := not_subset.1 hT
  exact diffOn_eq_zero_of_indep hiT (fun z u => hF fun j hj =>
    Function.update_of_ne (by rintro rfl; exact hiU (mem_coe.1 hj)) _ _) _

section Decomp

variable [Fintype ι]

/-- An anchored decomposition of `Q`: `Q = ∑_T h T`, where `h T` depends only on the coordinates
in `T` and is anchored in `T`. -/
def IsAnchoredDecomp (Q : (ι → G) → K) (h : Finset ι → (ι → G) → K) : Prop :=
  (∀ T, DependsOn (h T) (T : Set ι)) ∧ (∀ T, AnchoredOn T (h T)) ∧ ∀ y, Q y = ∑ T, h T y

/-- The reset difference in a support `S` with no non-zero component on a strict superset is
the component on `S`. -/
theorem diffOn_decomp {Q : (ι → G) → K} {h : Finset ι → (ι → G) → K}
    (hQ : IsAnchoredDecomp Q h) {S : Finset ι} (hmax : ∀ T, S ⊂ T → h T = 0) (y : ι → G) :
    diffOn S Q y = h S y := by
  obtain ⟨hdep, hanc, hsum⟩ := hQ
  rw [show Q = fun z => ∑ T, h T z from funext hsum, diffOn_sum, sum_eq_single S]
  · exact diffOn_of_anchoredOn (hanc S) y
  · intro T _ hTS
    by_cases hST : S ⊆ T
    · rw [hmax T (ssubset_of_subset_of_ne hST (Ne.symm hTS)), diffOn_zero]
    · obtain ⟨i, hiS, hiT⟩ := not_subset.1 hST
      exact diffOn_eq_zero_of_indep hiS (fun z u => hdep T fun j hj =>
        Function.update_of_ne (by rintro rfl; exact hiT (mem_coe.1 hj)) _ _) y
  · intro h
    exact absurd (mem_univ S) h

/-- The top component of any anchored decomposition is the full reset difference. -/
theorem top_eq_diffOn {Q : (ι → G) → K} {h : Finset ι → (ι → G) → K}
    (hQ : IsAnchoredDecomp Q h) : h univ = diffOn univ Q :=
  funext fun y => (diffOn_decomp hQ (fun T hT => absurd (subset_univ T) hT.2) y).symm

/-- Existence: `comp F` is an anchored decomposition of `F`. -/
theorem isAnchoredDecomp_comp (F : (ι → G) → K) : IsAnchoredDecomp F (comp F) := by
  refine ⟨fun T y y' hyy' => ?_, fun T y i hi hy => ?_, fun y => ?_⟩
  · simp only [comp]
    congr 1
    funext j
    by_cases h : j ∈ T
    · simp [keep, h, hyy' j h]
    · simp [keep, h]
  · exact diffOn_eq_zero_of_eq_one hi F (by simp [keep, hi, hy])
  · have := sum_diffOn_keep F y univ 1 fun _ _ => rfl
    rw [powerset_univ] at this
    have e : keep 1 univ y = y := by funext j; simp [keep]
    rw [e] at this
    exact this.symm

/-- Uniqueness: every anchored decomposition of `Q` is `comp Q`. -/
theorem comp_eq_of_isAnchoredDecomp {Q : (ι → G) → K} {h : Finset ι → (ι → G) → K}
    (hQ : IsAnchoredDecomp Q h) : h = comp Q := by
  funext T y
  obtain ⟨hdep, hanc, hsum⟩ := hQ
  rw [comp, show Q = fun z => ∑ T', h T' z from funext hsum, diffOn_sum, sum_eq_single T]
  · rw [diffOn_of_anchoredOn (hanc T)]
    exact hdep T fun j hj => by simp [keep, mem_coe.1 hj]
  · intro T' _ hne
    by_cases hT' : T' ⊆ T
    · obtain ⟨i, hiT, hiT'⟩ := not_subset.1 fun h => hne (Subset.antisymm hT' h)
      exact diffOn_eq_zero_of_indep hiT (fun z u => hdep T' fun j hj =>
        Function.update_of_ne (by rintro rfl; exact hiT' (mem_coe.1 hj)) _ _) _
    · obtain ⟨j, hjT', hjT⟩ := not_subset.1 hT'
      refine sum_eq_zero fun R _ => ?_
      rw [hanc T' _ j hjT' (by simp [resetSet, keep, hjT]), smul_zero]
  · intro h
    exact absurd (mem_univ T) h

/-- **The anchored form (§0).** Every function on `ι → G` has exactly one anchored
decomposition, for every abelian group `K`. -/
theorem existsUnique_anchoredDecomp (Q : (ι → G) → K) : ∃! h, IsAnchoredDecomp Q h :=
  ⟨comp Q, isAnchoredDecomp_comp Q, fun _ hh => comp_eq_of_isAnchoredDecomp hh⟩

/-- Block degree at most `D`: an anchored decomposition with no non-zero component on more than
`D` coordinates. -/
def BlockDegLE (Q : (ι → G) → K) (D : ℕ) : Prop :=
  ∃ h, IsAnchoredDecomp Q h ∧ ∀ T, D < #T → h T = 0

theorem blockDegLE_iff {Q : (ι → G) → K} {D : ℕ} :
    BlockDegLE Q D ↔ ∀ T, D < #T → comp Q T = 0 := by
  constructor
  · rintro ⟨h, hQ, hD⟩
    rw [← comp_eq_of_isAnchoredDecomp hQ]
    exact hD
  · exact fun hD => ⟨comp Q, isAnchoredDecomp_comp Q, hD⟩

end Decomp

end Subsets

/-! ## Part 5. Ternary lines in slot form -/

section Ternary

variable {G : Type*} [Group G] {K : Type*} [AddCommGroup K]

/-- The ordered product of the three slots of a ternary line. -/
def tern (t : Fin 3 → G) : G := t 0 * t 1 * t 2

/-- **Arbitrary slots (§1, target (a)).** Under `NoHom G K`, for every non-empty set `P` of
private slots of an ordered ternary product and arbitrary fixed letters `c` on the other slots,
the reset difference in `P` of `f(t₀ t₁ t₂)` vanishing for all private values forces `f` to be
constant. -/
theorem const_of_tern (hG : NoHom G K) {P : Finset (Fin 3)} (hP : P.Nonempty) (c : Fin 3 → G)
    {f : G → K}
    (hf : ∀ t : Fin 3 → G, (∀ j ∉ P, t j = c j) → diffOn P (fun t => f (tern t)) t = 0)
    (g : G) : f g = f 1 := by
  have key : ∀ P : Finset (Fin 3), P.Nonempty → P = {0} ∨ P = {1} ∨ P = {2} ∨ P = {0, 1} ∨
      P = {0, 2} ∨ P = {1, 2} ∨ P = {0, 1, 2} := by decide
  rcases key P hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine const_of_lineDiff hG one_ne_zero ![1, c 1 * c 2] (fun x => ?_) g
    rw [← hf ![x 0, c 1, c 2] (by intro j hj; fin_cases j <;> simp_all)]
    simp [lineDiff_succ, lineDiff_zero, diffOn_singleton, tern, mul_assoc]
  · refine const_of_lineDiff hG one_ne_zero ![c 0, c 2] (fun x => ?_) g
    rw [← hf ![c 0, x 0, c 2] (by intro j hj; fin_cases j <;> simp_all)]
    simp [lineDiff_succ, lineDiff_zero, diffOn_singleton, tern, mul_assoc]
  · refine const_of_lineDiff hG one_ne_zero ![c 0 * c 1, 1] (fun x => ?_) g
    rw [← hf ![c 0, c 1, x 0] (by intro j hj; fin_cases j <;> simp_all)]
    simp [lineDiff_succ, lineDiff_zero, diffOn_singleton, tern, mul_assoc]
  · refine const_of_lineDiff hG two_ne_zero ![1, 1, c 2] (fun x => ?_) g
    rw [← hf ![x 0, x 1, c 2] (by intro j hj; fin_cases j <;> simp_all)]
    simp [lineDiff_succ, lineDiff_zero, diffOn_insert, diffOn_singleton, tern, mul_assoc,
      Fin.tail]
    abel
  · refine const_of_lineDiff hG two_ne_zero ![1, c 1, 1] (fun x => ?_) g
    rw [← hf ![x 0, c 1, x 1] (by intro j hj; fin_cases j <;> simp_all)]
    simp [lineDiff_succ, lineDiff_zero, diffOn_insert, diffOn_singleton, tern, mul_assoc,
      Fin.tail]
    abel
  · refine const_of_lineDiff hG two_ne_zero ![c 0, 1, 1] (fun x => ?_) g
    rw [← hf ![c 0, x 0, x 1] (by intro j hj; fin_cases j <;> simp_all)]
    simp [lineDiff_succ, lineDiff_zero, diffOn_insert, diffOn_singleton, tern, mul_assoc,
      Fin.tail]
    abel
  · refine const_of_lineDiff hG three_ne_zero ![1, 1, 1, 1] (fun x => ?_) g
    rw [← hf ![x 0, x 1, x 2] (by intro j hj; fin_cases j <;> simp_all)]
    simp [lineDiff_succ, lineDiff_zero, diffOn_insert, diffOn_singleton, tern, mul_assoc,
      Fin.tail]
    abel

/-- Kernel form on anchored functions. -/
theorem eq_zero_of_tern (hG : NoHom G K) {P : Finset (Fin 3)} (hP : P.Nonempty) (c : Fin 3 → G)
    {f : G → K} (h1 : f 1 = 0)
    (hf : ∀ t : Fin 3 → G, (∀ j ∉ P, t j = c j) → diffOn P (fun t => f (tern t)) t = 0) :
    f = 0 := by
  funext g
  rw [Pi.zero_apply, const_of_tern hG hP c hf g, h1]

/-- **Injectivity on anchored functions, slot form.** -/
theorem tern_injective (hG : NoHom G K) {P : Finset (Fin 3)} (hP : P.Nonempty) (c : Fin 3 → G)
    {f f' : G → K} (h1 : f 1 = 0) (h1' : f' 1 = 0)
    (hf : ∀ t : Fin 3 → G, (∀ j ∉ P, t j = c j) →
      diffOn P (fun t => f (tern t)) t = diffOn P (fun t => f' (tern t)) t) : f = f' := by
  refine sub_eq_zero.1 (eq_zero_of_tern hG hP c (f := f - f') (by simp [h1, h1']) fun t ht => ?_)
  rw [show (fun t => (f - f') (tern t)) = (fun t => f (tern t)) - (fun t => f' (tern t)) from rfl,
    diffOn_sub, hf t ht, sub_self]

end Ternary

/-! ## Part 6. The claw: vary the centre after differentiating the leaves -/

section Claw

variable {G : Type*} [Group G] {K : Type*} [AddCommGroup K]

/-- **Separation.** If `h 1 = 0` and `h g + l = 0` for every `g`, then `l = 0` and `h = 0`. -/
theorem separation {Y : Type*} {h : G → Y → K} {l : Y → K} (h1 : h 1 = 0)
    (hs : ∀ g, h g + l = 0) : l = 0 ∧ h = 0 := by
  have hl : l = 0 := by simpa [h1] using hs 1
  refine ⟨hl, funext fun g => ?_⟩
  simpa [hl] using hs g

/-- The centre's output: the product of the central letters in the order `σ`. -/
def centre (σ : Equiv.Perm (Fin 3)) (z : Fin 3 → G) : G := z (σ 0) * z (σ 1) * z (σ 2)

/-- Every letter is attained by the centre (two central letters `1`). -/
theorem centre_mulSingle (σ : Equiv.Perm (Fin 3)) (g : G) :
    centre σ (Pi.mulSingle (σ 0) g) = g := by
  have h1 : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
  have h2 : σ 2 ≠ σ 0 := σ.injective.ne (by decide)
  simp [centre, h1, h2]

/-- **The claw (§3).** Outer line `i` has two leaves and its central letter `z i` in the slot
`k i`; the centre multiplies the central letters in the order `σ`. If `h(g, y) + l(y)`, with `h`
and `l` anchored in the three outer coordinates and `h` anchored in `g`, has zero six-leaf reset
difference for all central letters and leaves, then `h = 0` and `l = 0`. -/
theorem claw (hG : NoHom G K) (σ : Equiv.Perm (Fin 3)) (k : Fin 3 → Fin 3)
    {h : G → (Fin 3 → G) → K} {l : (Fin 3 → G) → K} (hg : ∀ y, h 1 y = 0)
    (hh : ∀ g (y : Fin 3 → G) i, y i = 1 → h g y = 0)
    (hl : ∀ (y : Fin 3 → G) i, y i = 1 → l y = 0)
    (hD : ∀ z w, multiDiff (r := fun _ => 2) (fun i => Pi.mulSingle (k i) (z i))
      (fun y => h (centre σ z) y + l y) w = 0) : h = 0 ∧ l = 0 := by
  -- for each `g`, choose central letters with centre output `g` and use tensor injectivity
  have hs : ∀ g, h g + l = 0 := fun g =>
    multiDiff_eq_zero hG (r := fun _ => 2) (fun _ => two_ne_zero)
      (fun i => Pi.mulSingle (k i) ((Pi.mulSingle (σ 0) g : Fin 3 → G) i))
      (h := fun y => h g y + l y)
      (fun y i hy => by simp [hh g y i hy, hl y i hy])
      (fun w => by simpa [centre_mulSingle] using hD (Pi.mulSingle (σ 0) g) w)
  exact (separation (funext hg) hs).symm

end Claw

/-! ## Part 7. The obstruction to the full nine-variable reset -/

section Obstruction

variable {G : Type*} [Group G]

/-- The claw outputs `y₀ = x₀x₁x₂` (centre), `y₁ = x₀x₃x₄`, `y₂ = x₁x₅x₆`, `y₃ = x₂x₇x₈`. -/
def clawOut (x : Fin 9 → G) : Fin 4 → G :=
  ![x 0 * x 1 * x 2, x 0 * x 3 * x 4, x 1 * x 5 * x 6, x 2 * x 7 * x 8]

/-- **The one-line identity.** `y₁⁻¹ y₀ = (x₃x₄)⁻¹ (x₁x₂)`. -/
theorem clawOut_ratio (x : Fin 9 → G) :
    (clawOut x 1)⁻¹ * clawOut x 0 = (x 3 * x 4)⁻¹ * (x 1 * x 2) := by
  simp [clawOut, mul_assoc]

/-- `y₁⁻¹ y₀` does not depend on the shared central letter `x₀`. -/
theorem clawOut_ratio_update (x : Fin 9 → G) (u : G) :
    (clawOut (Function.update x 0 u) 1)⁻¹ * clawOut (Function.update x 0 u) 0 =
      (clawOut x 1)⁻¹ * clawOut x 0 := by
  rw [clawOut_ratio, clawOut_ratio]
  simp

/-- **The nine-variable reset kills `Φ(y₁⁻¹y₀, y₂, y₃)`** for every `Φ`. -/
theorem nine_reset_eq_zero {K : Type*} [AddCommGroup K] (Φ : G → G → G → K) (x : Fin 9 → G) :
    ∑ s : Fin 9 → Bool, sgn s • Φ ((clawOut (reset s x) 1)⁻¹ * clawOut (reset s x) 0)
      (clawOut (reset s x) 2) (clawOut (reset s x) 3) = 0 := by
  rw [sum_sgn_reset (fun z => Φ ((clawOut z 1)⁻¹ * clawOut z 0) (clawOut z 2) (clawOut z 3)) x]
  refine diffOn_eq_zero_of_indep (mem_univ 0) (fun z u => ?_) x
  rw [clawOut_ratio_update]
  simp [clawOut]

/-- The products `φ(y₁⁻¹y₀) ψ(y₂) χ(y₃)` of the note. -/
theorem nine_reset_product {R : Type*} [Ring R] (φ ψ χ : G → R) (x : Fin 9 → G) :
    ∑ s : Fin 9 → Bool, sgn s • (φ ((clawOut (reset s x) 1)⁻¹ * clawOut (reset s x) 0) *
      ψ (clawOut (reset s x) 2) * χ (clawOut (reset s x) 3)) = 0 :=
  nine_reset_eq_zero (fun a b c => φ a * ψ b * χ c) x

variable [DecidableEq G] {R : Type*} [Ring R]

/-- The checker's function `[y₁⁻¹y₀ = g][y₂ = h][y₃ = k]` on `G⁴`. -/
def obsPoly (g h k : G) (y : Fin 4 → G) : R :=
  (if (y 1)⁻¹ * y 0 = g then 1 else 0) * (if y 2 = h then 1 else 0) *
    (if y 3 = k then 1 else 0)

/-- Its pullback along the claw is killed by the nine-variable reset. -/
theorem nine_reset_obsPoly (g h k : G) (x : Fin 9 → G) :
    ∑ s : Fin 9 → Bool, sgn s • obsPoly (R := R) g h k (clawOut (reset s x)) = 0 :=
  nine_reset_product (fun a => if a = g then 1 else 0) (fun b => if b = h then 1 else 0)
    (fun c => if c = k then 1 else 0) x

/-- The full four-coordinate reset difference of `obsPoly g h k` at `(ug, u, h, k)` is `1`. -/
theorem diffOn_obsPoly {g h k u : G} (hg : g ≠ 1) (hh : h ≠ 1) (hk : k ≠ 1) (hu : u ≠ 1)
    (hug : u⁻¹ ≠ g) : diffOn univ (obsPoly (R := R) g h k) ![u * g, u, h, k] = 1 := by
  rw [← sum_sgn_reset]
  simp only [sum_pi_bool, sum_pi_bool_zero]
  simp [sgn, reset, obsPoly, Fin.prod_univ_succ, hu, hug, hg.symm, hh.symm, hk.symm]

/-- The anchored quartic component of `obsPoly g h k` is `1` at `(ug, u, h, k)`. -/
theorem comp_univ_obsPoly {g h k u : G} (hg : g ≠ 1) (hh : h ≠ 1) (hk : k ≠ 1) (hu : u ≠ 1)
    (hug : u⁻¹ ≠ g) : comp (obsPoly (R := R) g h k) univ ![u * g, u, h, k] = 1 := by
  rw [top_eq_diffOn (isAnchoredDecomp_comp (obsPoly (R := R) g h k))]
  exact diffOn_obsPoly hg hh hk hu hug

/-- **`obsPoly g h k` is genuinely quartic**: it is not of block degree `≤ 3`. -/
theorem not_blockDegLE_obsPoly [Nontrivial R] {g h k u : G} (hg : g ≠ 1) (hh : h ≠ 1)
    (hk : k ≠ 1) (hu : u ≠ 1) (hug : u⁻¹ ≠ g) : ¬ BlockDegLE (obsPoly (R := R) g h k) 3 := by
  intro hQ
  have := congrFun (blockDegLE_iff.1 hQ univ (by simp)) ![u * g, u, h, k]
  rw [comp_univ_obsPoly hg hh hk hu hug, Pi.zero_apply] at this
  exact one_ne_zero this

/-- A witness `u ∉ {1, g⁻¹}` exists as soon as `|G| ≥ 3`. -/
theorem exists_ne_one_ne_inv [Fintype G] (hG : 2 < Fintype.card G) (g : G) :
    ∃ u : G, u ≠ 1 ∧ u⁻¹ ≠ g := by
  by_contra hc
  simp only [not_exists, not_and, ne_eq, not_not] at hc
  have hsub : (univ : Finset G) ⊆ {1, g⁻¹} := fun u _ => by
    by_cases hu : u = 1
    · simp [hu]
    · simp [← hc u hu]
  have := (card_le_card hsub).trans card_le_two
  rw [card_univ] at this
  omega

end Obstruction

/-! ## Part 8. The low-degree support bound (§5.1) -/

section Support

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {G : Type*} [Group G] {K : Type*}
  [AddCommGroup K]

/-- **Completion.** If the component on `S` is non-zero and no strict superset of `S` carries a
non-zero component, then for every assignment `y` off `S` some assignment on `S` makes `Q`
non-zero. -/
theorem exists_completion {Q : (ι → G) → K} {h : Finset ι → (ι → G) → K}
    (hQ : IsAnchoredDecomp Q h) {S : Finset ι} (hS : h S ≠ 0) (hmax : ∀ T, S ⊂ T → h T = 0)
    (y : ι → G) : ∃ y' : ι → G, (∀ i ∉ S, y' i = y i) ∧ Q y' ≠ 0 := by
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 hS
  set y₁ : ι → G := fun i => if i ∈ S then y₀ i else y i with hy₁
  have h1 : h S y₁ = h S y₀ := hQ.1 S fun i hi => by simp [y₁, mem_coe.1 hi]
  have h2 : diffOn S Q y₁ ≠ 0 := by
    rw [diffOn_decomp hQ hmax, h1]
    exact hy₀
  obtain ⟨R, hR, hne⟩ := exists_ne_zero_of_sum_ne_zero h2
  refine ⟨resetSet R y₁, fun i hi => ?_, fun h0 => hne (by rw [h0, smul_zero])⟩
  have : i ∉ R := fun h => hi (mem_powerset.1 hR h)
  simp [resetSet, this, y₁, hi]

omit [DecidableEq ι] in
/-- A non-zero `Q` has a non-zero component of maximal cardinality; no strict superset carries a
non-zero component. -/
theorem exists_max_component {Q : (ι → G) → K} {h : Finset ι → (ι → G) → K}
    (hQ : IsAnchoredDecomp Q h) (hne : Q ≠ 0) :
    ∃ S, h S ≠ 0 ∧ (∀ T, h T ≠ 0 → #T ≤ #S) ∧ ∀ T, S ⊂ T → h T = 0 := by
  classical
  have hex : (univ.filter fun T => h T ≠ 0).Nonempty := by
    by_contra hc
    apply hne
    funext y
    rw [hQ.2.2 y, Pi.zero_apply]
    refine sum_eq_zero fun T _ => ?_
    by_contra hT
    exact hc ⟨T, mem_filter.2 ⟨mem_univ T, fun e => hT (by rw [e, Pi.zero_apply])⟩⟩
  obtain ⟨S, hS, hSmax⟩ := exists_max_image _ card hex
  refine ⟨S, (mem_filter.1 hS).2, fun T hT => hSmax T (mem_filter.2 ⟨mem_univ T, hT⟩),
    fun T hT => ?_⟩
  by_contra hT0
  exact absurd (card_lt_card hT) (not_lt.2 (hSmax T (mem_filter.2 ⟨mem_univ T, hT0⟩)))

/-- **§5.1, pointwise form.** A non-zero `Q` of block degree `≤ D` has a set `S` of at most `D`
coordinates such that every assignment off `S` extends to a point where `Q ≠ 0`. -/
theorem exists_ne_zero_of_blockDegLE {Q : (ι → G) → K} {D : ℕ} (hQ : BlockDegLE Q D)
    (hne : Q ≠ 0) : ∃ S : Finset ι, #S ≤ D ∧
      ∀ y : ι → G, ∃ y' : ι → G, (∀ i ∉ S, y' i = y i) ∧ Q y' ≠ 0 := by
  obtain ⟨h, hQ, hD⟩ := hQ
  obtain ⟨S, hS, -, hmax⟩ := exists_max_component hQ hne
  exact ⟨S, not_lt.1 fun hc => hS (hD S hc), exists_completion hQ hS hmax⟩

variable [Fintype G] [DecidableEq K]

/-- Counting the completions: `q^N ≤ q^{|S|} · #{Q ≠ 0}`. -/
theorem card_le_card_ne_zero {Q : (ι → G) → K} {S : Finset ι}
    (hS : ∀ y : ι → G, ∃ y' : ι → G, (∀ i ∉ S, y' i = y i) ∧ Q y' ≠ 0) :
    Fintype.card G ^ Fintype.card ι ≤
      Fintype.card G ^ #S * #(univ.filter fun y : ι → G => Q y ≠ 0) := by
  classical
  choose c hc using hS
  set A := univ.filter fun y : ι → G => ∀ i ∈ S, y i = 1 with hA
  -- the completions of the assignments that are `1` on `S` are distinct
  have hAB : #A ≤ #(univ.filter fun y : ι → G => Q y ≠ 0) := by
    refine card_le_card_of_injOn c (fun y _ => by simp [(hc y).2]) fun y hy y' hy' e => ?_
    funext i
    by_cases hi : i ∈ S
    · rw [mem_coe, hA, mem_filter] at hy hy'
      rw [hy.2 i hi, hy'.2 i hi]
    · rw [← (hc y).1 i hi, ← (hc y').1 i hi, e]
  -- and there are `q^N / q^{|S|}` of them
  have hmem : ∀ y : ι → G, resetSet S y ∈ A := fun y =>
    mem_filter.2 ⟨mem_univ _, fun i hi => by simp [resetSet, hi]⟩
  have hinj : Function.Injective fun y : ι → G =>
      ((⟨resetSet S y, hmem y⟩ : A), fun i : S => y i) := by
    intro y y' e
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at e
    funext i
    by_cases hi : i ∈ S
    · exact congrFun e.2 ⟨i, hi⟩
    · simpa [resetSet, hi] using congrFun e.1 i
  have := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun] at this
  calc Fintype.card G ^ Fintype.card ι ≤ #A * Fintype.card G ^ #S := this
    _ ≤ #(univ.filter fun y : ι → G => Q y ≠ 0) * Fintype.card G ^ #S :=
        Nat.mul_le_mul_right _ hAB
    _ = _ := mul_comm _ _

/-- **The `q^{-D}` bound (§5.1).** A non-zero `Q` of block degree `≤ D` on `ι → G` satisfies
`q^N ≤ q^D · #{Q ≠ 0}`, i.e. `Pr[Q ≠ 0] ≥ q^{-D}` under the uniform law. -/
theorem pow_le_card_ne_zero {Q : (ι → G) → K} {D : ℕ} (hQ : BlockDegLE Q D) (hne : Q ≠ 0) :
    Fintype.card G ^ Fintype.card ι ≤
      Fintype.card G ^ D * #(univ.filter fun y : ι → G => Q y ≠ 0) := by
  obtain ⟨S, hSD, hS⟩ := exists_ne_zero_of_blockDegLE hQ hne
  exact (card_le_card_ne_zero hS).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Fintype.card_pos hSD))

end Support

section Pullback

variable {G : Type*} [Group G] {K : Type*} [AddCommGroup K] {n m : ℕ}

omit [AddCommGroup K] in
/-- A function of the outputs in `T` depends only on the hidden letters in the scopes of `T`. -/
theorem dependsOn_hostMap (W : Fin m → Fin 3 → Fin n) {F : (Fin m → G) → K}
    {T : Finset (Fin m)} (hF : DependsOn F (T : Set (Fin m))) :
    DependsOn (fun z => F (HostMap.hostMap W z))
      ((T.biUnion fun j => univ.image (W j) : Finset (Fin n)) : Set (Fin n)) := by
  intro z z' hz
  refine hF fun j hj => ?_
  have e : ∀ r, z (W j r) = z' (W j r) := fun r =>
    hz _ (mem_coe.2 (mem_biUnion.2 ⟨j, mem_coe.1 hj, mem_image_of_mem _ (mem_univ r)⟩))
  simp only [HostMap.hostMap_apply, e]

/-- The scopes of `T` cover at most `3 |T|` hidden variables. -/
theorem card_scope_le (W : Fin m → Fin 3 → Fin n) (T : Finset (Fin m)) :
    #(T.biUnion fun j => univ.image (W j)) ≤ 3 * #T := by
  refine card_biUnion_le.trans ?_
  calc ∑ j ∈ T, #(univ.image (W j)) ≤ ∑ _j ∈ T, 3 :=
        sum_le_sum fun j _ => card_image_le.trans (by simp)
    _ = 3 * #T := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **Pullback degree.** If `Q` has block degree `≤ d` in the outputs, `Q ∘ F_H` has block
degree `≤ 3d` in the hidden letters. -/
theorem blockDegLE_hostMap (W : Fin m → Fin 3 → Fin n) {Q : (Fin m → G) → K} {d : ℕ}
    (hQ : BlockDegLE Q d) : BlockDegLE (fun z => Q (HostMap.hostMap W z)) (3 * d) := by
  obtain ⟨h, hdec, hd⟩ := hQ
  rw [blockDegLE_iff]
  intro T' hT'
  have e : (fun z => Q (HostMap.hostMap W z)) = fun z => ∑ T, h T (HostMap.hostMap W z) :=
    funext fun z => hdec.2.2 _
  funext y
  rw [e, comp_sum, Pi.zero_apply]
  refine sum_eq_zero fun T _ => ?_
  by_cases hT : d < #T
  · simp [hd T hT, comp, diffOn]
  · rw [comp_eq_zero_of_dependsOn (dependsOn_hostMap W (hdec.1 T)) fun hsub => ?_]
    · rfl
    · have := (card_le_card hsub).trans (card_scope_le W T)
      omega

variable [Fintype G] [DecidableEq K]

/-- **§5.1 on the host.** If `Q` has block degree `≤ d` and `Q ∘ F_H` is not identically zero,
then `q^n ≤ q^{3d} · #{z | Q(F_H z) ≠ 0}`; for `d = 4` this is `Pr_z[Q(F_H z) ≠ 0] ≥ q^{-12}`. -/
theorem pow_le_card_pullback (W : Fin m → Fin 3 → Fin n) {Q : (Fin m → G) → K} {d : ℕ}
    (hQ : BlockDegLE Q d) (hne : ∃ z, Q (HostMap.hostMap W z) ≠ 0) :
    Fintype.card G ^ n ≤ Fintype.card G ^ (3 * d) *
      #(univ.filter fun z : Fin n → G => Q (HostMap.hostMap W z) ≠ 0) := by
  have := pow_le_card_ne_zero (blockDegLE_hostMap W hQ) fun h0 => by
    obtain ⟨z, hz⟩ := hne
    exact hz (congrFun h0 z)
  simpa using this

/-- **`R-AI_p(4, ε₀)` for `ε₀ < q^{-12}`, from exact AI.** Given exact AI at degree `4` on the
host (hypothesis `hAI`, the conclusion of the note's Theorem 3), a `Q` of block degree `≤ 4`
whose pullback is non-zero on fewer than a `q^{-12}` fraction of the hidden words is zero. -/
theorem eq_zero_of_rare (W : Fin m → Fin 3 → Fin n)
    (hAI : ∀ Q : (Fin m → G) → K, BlockDegLE Q 4 → (∀ z, Q (HostMap.hostMap W z) = 0) → Q = 0)
    {Q : (Fin m → G) → K} (hQ : BlockDegLE Q 4)
    (hrare : Fintype.card G ^ 12 *
      #(univ.filter fun z : Fin n → G => Q (HostMap.hostMap W z) ≠ 0) < Fintype.card G ^ n) :
    Q = 0 := by
  refine hAI Q hQ fun z => ?_
  by_contra hz
  exact absurd (pow_le_card_pullback W hQ ⟨z, hz⟩) (not_le.2 hrare)

end Pullback

/-! ## Part 9. `A₅` -/

section A5

variable {K : Type*} [AddCommGroup K]

/-- The local lemma over `A₅`, for every abelian group `K`. -/
theorem const_of_lineDiff_A5 {r : ℕ} (hr : r ≠ 0) (a : Fin (r + 1) → alternatingGroup (Fin 5))
    {f : alternatingGroup (Fin 5) → K} (hf : ∀ x, lineDiff a f x = 0) (g) : f g = f 1 :=
  const_of_lineDiff alternatingGroup_five_noHom hr a hf g

/-- The slot form over `A₅`. -/
theorem const_of_tern_A5 {P : Finset (Fin 3)} (hP : P.Nonempty)
    (c : Fin 3 → alternatingGroup (Fin 5)) {f : alternatingGroup (Fin 5) → K}
    (hf : ∀ t, (∀ j ∉ P, t j = c j) → diffOn P (fun t => f (tern t)) t = 0) (g) : f g = f 1 :=
  const_of_tern alternatingGroup_five_noHom hP c hf g

/-- Tensor injectivity over `A₅`. -/
theorem multiDiff_eq_zero_A5 {k : ℕ} {r : Fin k → ℕ} (hr : ∀ i, r i ≠ 0)
    (a : ∀ i, Fin (r i + 1) → alternatingGroup (Fin 5))
    {h : (Fin k → alternatingGroup (Fin 5)) → K}
    (ha : ∀ y i, y i = 1 → h y = 0) (hz : ∀ x, multiDiff a h x = 0) : h = 0 :=
  multiDiff_eq_zero alternatingGroup_five_noHom hr a ha hz

/-- The claw over `A₅`. -/
theorem claw_A5 (σ : Equiv.Perm (Fin 3)) (k : Fin 3 → Fin 3)
    {h : alternatingGroup (Fin 5) → (Fin 3 → alternatingGroup (Fin 5)) → K}
    {l : (Fin 3 → alternatingGroup (Fin 5)) → K} (hg : ∀ y, h 1 y = 0)
    (hh : ∀ g y i, y i = 1 → h g y = 0) (hl : ∀ y i, y i = 1 → l y = 0)
    (hD : ∀ z w, multiDiff (r := fun _ => 2) (fun i => Pi.mulSingle (k i) (z i))
      (fun y => h (centre σ z) y + l y) w = 0) : h = 0 ∧ l = 0 :=
  claw alternatingGroup_five_noHom σ k hg hh hl hD

theorem card_A5 : Fintype.card (alternatingGroup (Fin 5)) = 60 := by
  rw [card_alternatingGroup, Fintype.card_fin]
  rfl

/-- **The obstruction over `A₅`.** For `g, h, k ≠ 1` and every non-trivial ring, the checker's
function is not of block degree `≤ 3`, yet the nine-variable reset of its pullback along the
claw vanishes at every point. -/
theorem obstruction_A5 {R : Type*} [Ring R] [Nontrivial R] {g h k : alternatingGroup (Fin 5)}
    (hg : g ≠ 1) (hh : h ≠ 1) (hk : k ≠ 1) :
    ¬ BlockDegLE (obsPoly (R := R) g h k) 3 ∧
      ∀ x, ∑ s : Fin 9 → Bool, sgn s • obsPoly (R := R) g h k (clawOut (reset s x)) = 0 := by
  obtain ⟨u, hu, hug⟩ := exists_ne_one_ne_inv (by rw [card_A5]; norm_num) g
  exact ⟨not_blockDegLE_obsPoly hg hh hk hu hug, nine_reset_obsPoly g h k⟩

end A5

end DegreeFourLocal
