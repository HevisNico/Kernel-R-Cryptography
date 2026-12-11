import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp

/-! # AND gates and the Fourier ℓ₁-norm

Formalises the classical bound "a circuit over `{∧, ⊕, 1}` with `s` binary AND gates, free XOR
and any fan-out has Fourier ℓ₁-norm at most `2^s`" (HOST-MAP, Corollary 3.2′(vi):
`C = ℓ₀ + G(2s affine forms)`, so `A ≤ 2^s`), and its exact consequence for inner-product
parities: with `t` AND gates, the best average correlation with `x ⬝ r` over `r`, in absolute
value and averaged over `x ∈ F₂^v`, is exactly `min 1 (2^(t - v))`.

Setting. Bits are `ZMod 2`. `sgn a = (-1)^a ∈ ℝ`, `chi α x = sgn (α ⬝ x)` is the character of
`α : ι → ZMod 2`, `coeff F α = 2^(-|ι|) ∑ x, F x * chi α x` is the Fourier coefficient of
`F : (ι → ZMod 2) → ℝ`, and `l1 F = ∑ α, |coeff F α|`. `Affine ι` is an affine form
`x ↦ lin ⬝ x + const`. `XorAndCircuit N s` is a straight-line program on `N` inputs with `s`
AND gates: `gate u w C` takes the AND of two affine forms of the current signals (inputs, then
the earlier AND outputs) and appends it as a new signal for the rest `C`; `out ℓ` returns an
affine form of the signals. XOR and the constant are free, fan-out is unrestricted. For
`f : (Fin (v + v) → ZMod 2) → ZMod 2`, read at `(x, r)` as `f (Fin.append x r)`,
`corr f x = 2^(-v) ∑ r, sgn (f (x, r) + x ⬝ r)` and `score f = 2^(-v) ∑ x, |corr f x|`.

Main results
1. Fourier basics. `sum_sgn_dot`: `∑ x, sgn (w ⬝ x) = 2^|ι|` if `w = 0` and `0` otherwise;
   `sum_chi_mul_chi` (orthogonality); `inversion`: `F x = ∑ α, coeff F α * chi α x`;
   `parseval`: `∑ α, coeff F α ^ 2 = 2^(-|ι|) ∑ x, F x ^ 2`.
2. ℓ₁-norm. `l1_le_of_repr`: if `F = ∑ j, c j * chi (γ j)`, then `l1 F ≤ ∑ j, |c j|`;
   `l1_sq_le` (Cauchy–Schwarz) and `l1_sq_le_sgn`: `(l1 (sgn ∘ f))^2 ≤ 2^|ι|`.
3. **(a) Composition.** `l1_affine_comp_le`: for `f = ℓ₀ + G ∘ M` with `ℓ₀` affine and
   `M : κ → Affine ι`, `l1 (sgn ∘ f) ≤ l1 (sgn ∘ G)` (the character `(-1)^ℓ₀` and the shifts
   only change signs, and `M` only merges coefficients); `l1_affine_comp_sq_le`:
   `(l1 (sgn ∘ f))^2 ≤ 2^|κ|`; `l1_affine_comp_le_sqrt`: `l1 (sgn ∘ f) ≤ √(2^|κ|)`;
   `l1_affine_comp_le_two_pow`: `l1 (sgn ∘ f) ≤ 2^s` when `|κ| = 2s`.
4. **Structure.** `XorAndCircuit.exists_affine_rep`: every program with `s` AND gates has
   `eval C x = ℓ₀.eval x + G (fun k => (M k).eval x)` for affine `ℓ₀`, `M : Fin (2 * s) → _`
   and some `G` (`exists_affine_rep_prod`: the same with the operands of gate `j` at `(j, 0)`
   and `(j, 1)`).
5. **(b).** `XorAndCircuit.l1_eval_le`: `l1 (sgn ∘ eval C) ≤ 2^s`.
6. **(c) Upper bound.** `sum_abs_corr_le_l1`: `∑ x, |corr f x| ≤ l1 (sgn ∘ f)` for every
   `f`; `score_le_one`; `score_affine_comp_sq_le`: `(2^v * score f)^2 ≤ 2^|κ|` for every
   `f = ℓ₀ + G ∘ M`; `XorAndCircuit.score_le`: `score (eval C) ≤ min 1 (2^t / 2^v)` for every
   program with `t` AND gates.
7. **(d) Equality.** `ipCirc v t`: gate `j` computes `x_j ∧ r_j` (a dummy `0 ∧ 0` for
   `j ≥ v`) and the output is their XOR; `eval_ipCirc`: it computes `⊕_{i < min t v} x_i r_i`;
   `corr_ipCirc`: `corr_x = 1` if `x_i = 0` for all `i ≥ t` and `0` otherwise;
   `score_ipCirc_of_le`: `score = 2^t / 2^v` for `t ≤ v`; `score_ipCirc_of_ge`: `score = 1`
   for `t ≥ v`; `score_ipCirc`: `score = min 1 (2^t / 2^v)`.
8. **(e).** `isGreatest_score`: `min 1 (2^t / 2^v)` is the greatest score of a program with
   `t` AND gates on `F₂^v × F₂^v`; `two_pow_div_two_pow`: `2^t / 2^v = 2^(t - v)` (`zpow`).
-/

namespace AndFourier

open Finset

/-! ### Signs and characters -/

section Fourier

/-- The sign `(-1)^a` of a bit `a : ZMod 2`, as a real number. -/
def sgn (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

@[simp] theorem sgn_zero : sgn 0 = 1 := rfl

@[simp] theorem sgn_one : sgn 1 = -1 := rfl

/-- A bit is `0` or `1`. -/
theorem zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

/-- `sgn` turns XOR into multiplication. -/
theorem sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    simp only [h11, add_zero, zero_add, sgn_zero, sgn_one] <;> norm_num

/-- A sign has absolute value `1`. -/
@[simp] theorem abs_sgn (a : ZMod 2) : |sgn a| = 1 := by
  unfold sgn; split_ifs <;> norm_num

/-- A sign squares to `1`. -/
@[simp] theorem sgn_mul_self (a : ZMod 2) : sgn a * sgn a = 1 := by
  unfold sgn; split_ifs <;> norm_num

/-- `sgn` turns a XOR of many bits into a product. -/
theorem sgn_sum {κ : Type*} (s : Finset κ) (f : κ → ZMod 2) :
    sgn (∑ k ∈ s, f k) = ∏ k ∈ s, sgn (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, sgn_add, ih]

/-- Over `ZMod 2` every vector is its own negative. -/
theorem neg_vec {ι : Type*} (β : ι → ZMod 2) : -β = β :=
  funext fun i => ZMod.neg_eq_self_mod_two (β i)

/-- Over `ZMod 2`, `α + β = 0` iff `α = β`. -/
theorem vec_add_eq_zero_iff {ι : Type*} (α β : ι → ZMod 2) : α + β = 0 ↔ α = β := by
  rw [add_eq_zero_iff_eq_neg, neg_vec]

section Chi

variable {ι : Type*} [Fintype ι]

/-- The character `χ_α(x) = (-1)^(α ⬝ x)`. -/
def chi (α x : ι → ZMod 2) : ℝ := sgn (α ⬝ᵥ x)

/-- `χ_α(x) = χ_x(α)`. -/
theorem chi_comm (α x : ι → ZMod 2) : chi α x = chi x α := by rw [chi, chi, dotProduct_comm]

/-- `χ_α χ_β = χ_(α + β)`. -/
theorem chi_mul_chi (α β x : ι → ZMod 2) : chi α x * chi β x = chi (α + β) x := by
  rw [chi, chi, chi, add_dotProduct, sgn_add]

end Chi

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The character sum: `∑ x, (-1)^(w ⬝ x)` is `2^|ι|` at `w = 0` and vanishes elsewhere. -/
theorem sum_sgn_dot (w : ι → ZMod 2) :
    ∑ x : ι → ZMod 2, sgn (w ⬝ᵥ x) = if w = 0 then 2 ^ Fintype.card ι else 0 := by
  have key : ∑ x : ι → ZMod 2, sgn (w ⬝ᵥ x) = ∏ i, (if w i = 0 then 2 else 0 : ℝ) := by
    simp_rw [dotProduct, sgn_sum]
    rw [← Fintype.prod_sum (fun i b => sgn (w i * b))]
    refine prod_congr rfl fun i _ => ?_
    have : (univ : Finset (ZMod 2)) = {0, 1} := rfl
    rw [this, sum_pair (by decide)]
    by_cases h : w i = 0 <;> simp [sgn, h]
    norm_num
  rw [key]
  split_ifs with hw
  · simp [hw]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

/-- Orthogonality of characters. -/
theorem sum_chi_mul_chi (α β : ι → ZMod 2) :
    ∑ x, chi α x * chi β x = if α = β then 2 ^ Fintype.card ι else 0 := by
  simp_rw [chi_mul_chi, chi, sum_sgn_dot, vec_add_eq_zero_iff]

/-! ### Fourier coefficients and the Fourier ℓ₁-norm -/

/-- The Fourier coefficient `F̂(α) = 2^(-|ι|) ∑ x, F x χ_α(x)`. -/
noncomputable def coeff (F : (ι → ZMod 2) → ℝ) (α : ι → ZMod 2) : ℝ :=
  (2 ^ Fintype.card ι)⁻¹ * ∑ x, F x * chi α x

/-- The Fourier ℓ₁-norm `∑ α, |F̂(α)|`. -/
noncomputable def l1 (F : (ι → ZMod 2) → ℝ) : ℝ := ∑ α, |coeff F α|

/-- The Fourier ℓ₁-norm is nonnegative. -/
theorem l1_nonneg (F : (ι → ZMod 2) → ℝ) : 0 ≤ l1 F := sum_nonneg fun _ _ => abs_nonneg _

/-- The coefficients of a combination of characters `∑ j, c j χ_{γ j}`. -/
theorem coeff_of_repr {J : Type*} [Fintype J] (c : J → ℝ) (γ : J → ι → ZMod 2)
    (α : ι → ZMod 2) :
    coeff (fun x => ∑ j, c j * chi (γ j) x) α = ∑ j with γ j = α, c j := by
  have h2 : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
  rw [coeff, sum_filter]
  calc (2 ^ Fintype.card ι)⁻¹ * ∑ x, (∑ j, c j * chi (γ j) x) * chi α x
      = (2 ^ Fintype.card ι)⁻¹ * ∑ j, c j * ∑ x, chi (γ j) x * chi α x := by
        simp_rw [sum_mul, mul_sum]
        rw [sum_comm]
        simp_rw [mul_assoc]
    _ = ∑ j, if γ j = α then c j else 0 := by
        simp_rw [sum_chi_mul_chi, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        split_ifs
        · field_simp
        · simp

/-- **The ℓ₁-norm of any representation bounds the Fourier ℓ₁-norm.** If
`F = ∑ j, c j χ_{γ j}`, then `∑ α, |F̂(α)| ≤ ∑ j, |c j|`. -/
theorem l1_le_of_repr {J : Type*} [Fintype J] (F : (ι → ZMod 2) → ℝ) (c : J → ℝ)
    (γ : J → ι → ZMod 2) (hF : ∀ x, F x = ∑ j, c j * chi (γ j) x) : l1 F ≤ ∑ j, |c j| := by
  rw [show F = fun x => ∑ j, c j * chi (γ j) x from funext hF, l1]
  simp_rw [coeff_of_repr]
  calc ∑ α, |∑ j with γ j = α, c j| ≤ ∑ α, ∑ j with γ j = α, |c j| :=
        sum_le_sum fun α _ => abs_sum_le_sum_abs _ _
    _ = ∑ j, |c j| := sum_fiberwise _ _ _

/-- Fourier inversion: `F = ∑ α, F̂(α) χ_α`. -/
theorem inversion (F : (ι → ZMod 2) → ℝ) (x : ι → ZMod 2) :
    F x = ∑ α, coeff F α * chi α x := by
  have h2 : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
  calc F x = (2 ^ Fintype.card ι)⁻¹ * ∑ y, F y * ∑ α, chi y α * chi x α := by
        simp_rw [sum_chi_mul_chi, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
        field_simp
    _ = ∑ α, coeff F α * chi α x := by
        simp_rw [coeff, mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun α _ => sum_congr rfl fun y _ => ?_
        rw [chi_comm y α, chi_comm x α]
        ring

/-- Parseval: `∑ α, F̂(α)^2 = 2^(-|ι|) ∑ x, F x ^ 2`. -/
theorem parseval (F : (ι → ZMod 2) → ℝ) :
    ∑ α, coeff F α ^ 2 = (2 ^ Fintype.card ι)⁻¹ * ∑ x, F x ^ 2 := by
  have h2 : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
  have hS : ∀ α, (∑ x, F x * chi α x) ^ 2 = ∑ x, ∑ y, F x * F y * (chi x α * chi y α) := by
    intro α
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [chi_comm α x, chi_comm α y]
    ring
  calc ∑ α, coeff F α ^ 2
      = ((2 ^ Fintype.card ι)⁻¹) ^ 2 * ∑ x, ∑ y, F x * F y * ∑ α, chi x α * chi y α := by
        simp_rw [coeff, mul_pow, hS, ← mul_sum]
        congr 1
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        simp_rw [mul_sum]
    _ = (2 ^ Fintype.card ι)⁻¹ * ∑ x, F x ^ 2 := by
        simp_rw [sum_chi_mul_chi, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
        rw [← sum_mul]
        field_simp

/-- Cauchy–Schwarz: `(∑ α, |F̂(α)|)^2 ≤ 2^|ι| ∑ α, F̂(α)^2`. -/
theorem l1_sq_le (F : (ι → ZMod 2) → ℝ) :
    l1 F ^ 2 ≤ 2 ^ Fintype.card ι * ∑ α, coeff F α ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (ι → ZMod 2)))
    (f := fun α => |coeff F α|)
  simpa [l1, sq_abs, Fintype.card_fun, ZMod.card] using h

/-- A `±1`-valued function has `∑ α, F̂(α)^2 = 1`. -/
theorem sum_coeff_sq_sgn (f : (ι → ZMod 2) → ZMod 2) :
    ∑ α, coeff (fun x => sgn (f x)) α ^ 2 = 1 := by
  have h2 : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
  rw [parseval]
  simp_rw [sq, sgn_mul_self]
  simp [ZMod.card, h2]

/-- **Fourier ℓ₁-norm of a Boolean function on `|ι|` bits:** `(∑ α, |F̂(α)|)^2 ≤ 2^|ι|`. -/
theorem l1_sq_le_sgn (f : (ι → ZMod 2) → ZMod 2) :
    l1 (fun x => sgn (f x)) ^ 2 ≤ 2 ^ Fintype.card ι := by
  simpa [sum_coeff_sq_sgn] using l1_sq_le (fun x => sgn (f x))

end Fourier

/-! ### Affine forms and composition -/

/-- An affine form `x ↦ lin ⬝ x + const` on `ι → ZMod 2`. -/
structure Affine (ι : Type*) where
  /-- The linear part. -/
  lin : ι → ZMod 2
  /-- The constant term. -/
  const : ZMod 2

namespace Affine

variable {ι : Type*} [Fintype ι]

/-- Evaluation of an affine form. -/
def eval (ℓ : Affine ι) (x : ι → ZMod 2) : ZMod 2 := ℓ.lin ⬝ᵥ x + ℓ.const

variable {N : ℕ}

/-- Drop the coefficient of the last signal. -/
def init (ℓ : Affine (Fin (N + 1))) : Affine (Fin N) := ⟨fun i => ℓ.lin i.castSucc, ℓ.const⟩

/-- Evaluating on `Fin.snoc x b` splits off the last signal. -/
theorem eval_snoc (ℓ : Affine (Fin (N + 1))) (x : Fin N → ZMod 2) (b : ZMod 2) :
    ℓ.eval (Fin.snoc x b) = ℓ.init.eval x + ℓ.lin (Fin.last N) * b := by
  simp only [eval, init, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  ring

/-- Append a coefficient `e` for a new last signal. -/
def snocCoeff (ℓ : Affine (Fin N)) (e : ZMod 2) : Affine (Fin (N + 1)) :=
  ⟨Fin.snoc ℓ.lin e, ℓ.const⟩

/-- The extended form reads `x` as before and adds `e * b` for the new last signal. -/
theorem eval_snocCoeff (ℓ : Affine (Fin N)) (e : ZMod 2) (x : Fin N → ZMod 2) (b : ZMod 2) :
    (ℓ.snocCoeff e).eval (Fin.snoc x b) = ℓ.eval x + e * b := by
  simp only [eval, snocCoeff, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last]
  ring

/-- The form reading the signal `i`. -/
def var (i : Fin N) : Affine (Fin N) := ⟨Pi.single i 1, 0⟩

/-- `var i` evaluates to the `i`-th signal. -/
@[simp] theorem eval_var (i : Fin N) (x : Fin N → ZMod 2) : (var i).eval x = x i := by
  simp [eval, var]

/-- The zero form. -/
def zero : Affine (Fin N) := ⟨0, 0⟩

/-- The zero form evaluates to `0`. -/
@[simp] theorem eval_zero (x : Fin N → ZMod 2) : (zero : Affine (Fin N)).eval x = 0 := by
  simp [eval, zero]

end Affine

section Composition

open Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **(a), composition.** If `f = ℓ₀ + G ∘ M` with `ℓ₀` affine and `M` a family of affine
forms indexed by `κ`, then the Fourier ℓ₁-norm of `(-1)^f` is at most that of `(-1)^G`. -/
theorem l1_affine_comp_le (ℓ₀ : Affine ι) (M : κ → Affine ι) (G : (κ → ZMod 2) → ZMod 2) :
    l1 (fun x => sgn (ℓ₀.eval x + G (fun k => (M k).eval x))) ≤ l1 (fun y => sgn (G y)) := by
  set A : Matrix κ ι (ZMod 2) := Matrix.of fun k i => (M k).lin i
  set d : κ → ZMod 2 := fun k => (M k).const
  set g : (κ → ZMod 2) → ℝ := fun y => sgn (G y)
  refine (l1_le_of_repr _ (fun β => sgn ℓ₀.const * sgn (β ⬝ᵥ d) * coeff g β)
    (fun β => ℓ₀.lin + β ᵥ* A) fun x => ?_).trans_eq ?_
  · have hM : (fun k => (M k).eval x) = A *ᵥ x + d := rfl
    rw [hM, sgn_add, show sgn (G (A *ᵥ x + d)) = g (A *ᵥ x + d) from rfl, inversion g, mul_sum]
    refine sum_congr rfl fun β _ => ?_
    simp only [chi, Affine.eval, dotProduct_add, dotProduct_mulVec, add_dotProduct,
      sgn_add]
    ring
  · simp [l1, abs_mul, g]

/-- **(a).** `(∑ α, |F̂(α)|)^2 ≤ 2^|κ|` for `F = (-1)^(ℓ₀ + G ∘ M)`. -/
theorem l1_affine_comp_sq_le (ℓ₀ : Affine ι) (M : κ → Affine ι) (G : (κ → ZMod 2) → ZMod 2) :
    l1 (fun x => sgn (ℓ₀.eval x + G (fun k => (M k).eval x))) ^ 2 ≤ 2 ^ Fintype.card κ :=
  (pow_le_pow_left₀ (l1_nonneg _) (l1_affine_comp_le ℓ₀ M G) 2).trans (l1_sq_le_sgn G)

/-- **(a)**, square-root form: `∑ α, |F̂(α)| ≤ √(2^|κ|)`. -/
theorem l1_affine_comp_le_sqrt (ℓ₀ : Affine ι) (M : κ → Affine ι)
    (G : (κ → ZMod 2) → ZMod 2) :
    l1 (fun x => sgn (ℓ₀.eval x + G (fun k => (M k).eval x))) ≤ √(2 ^ Fintype.card κ) :=
  (Real.le_sqrt (l1_nonneg _) (by positivity)).mpr (l1_affine_comp_sq_le ℓ₀ M G)

/-- **(a)** with `2s` forms: `∑ α, |F̂(α)| ≤ 2^s`. -/
theorem l1_affine_comp_le_two_pow {s : ℕ} (ℓ₀ : Affine ι) (M : Fin (2 * s) → Affine ι)
    (G : (Fin (2 * s) → ZMod 2) → ZMod 2) :
    l1 (fun x => sgn (ℓ₀.eval x + G (fun k => (M k).eval x))) ≤ 2 ^ s := by
  have h := l1_affine_comp_sq_le ℓ₀ M G
  rw [Fintype.card_fin, pow_mul'] at h
  exact (pow_le_pow_iff_left₀ (l1_nonneg _) (by positivity) two_ne_zero).mp h

end Composition

/-! ### Circuits with free XOR -/

/-- Straight-line programs over `ZMod 2` with `N` input signals and `s` binary AND gates, XOR
and the constant `1` being free. `gate u w C` computes the AND of the affine forms `u, w` of the
current signals; its output becomes the last signal of `C`, which runs on `N + 1` signals. So the
operands of the `j`-th AND gate are XORs of inputs, the constant and the `j` earlier AND outputs,
and `out ℓ` returns such a XOR. Fan-out is free: a signal may enter any number of forms. -/
inductive XorAndCircuit : ℕ → ℕ → Type
  /-- No more AND gates: return an affine form of the signals. -/
  | out {N : ℕ} (ℓ : Affine (Fin N)) : XorAndCircuit N 0
  /-- An AND gate of two affine forms, followed by the rest of the program. -/
  | gate {N s : ℕ} (u w : Affine (Fin N)) (C : XorAndCircuit (N + 1) s) :
      XorAndCircuit N (s + 1)

namespace XorAndCircuit

/-- Evaluation of a program on an input vector. -/
def eval : {N s : ℕ} → XorAndCircuit N s → (Fin N → ZMod 2) → ZMod 2
  | _, _, out ℓ, x => ℓ.eval x
  | _, _, gate u w C, x => C.eval (Fin.snoc x (u.eval x * w.eval x))

/-- **Structure, product indexing.** A program with `s` AND gates is `ℓ₀ + G(m)` for an affine
`ℓ₀` and `2s` affine forms `m (j, 0), m (j, 1)`, the operands of gate `j` written in the inputs. -/
theorem exists_affine_rep_prod : ∀ {N s : ℕ} (C : XorAndCircuit N s),
    ∃ (ℓ₀ : Affine (Fin N)) (M : Fin s × Fin 2 → Affine (Fin N))
      (G : (Fin s × Fin 2 → ZMod 2) → ZMod 2),
      ∀ x, C.eval x = ℓ₀.eval x + G (fun k => (M k).eval x)
  | _, _, out ℓ => ⟨ℓ, fun k => k.1.elim0, fun _ => 0, fun x => by simp [eval]⟩
  | N, _, gate u w C => by
    obtain ⟨ℓ₀, M, G, h⟩ := exists_affine_rep_prod C
    refine ⟨ℓ₀.init, fun k => Fin.cases (![u, w] k.2) (fun j => (M (j, k.2)).init) k.1,
      fun z => ℓ₀.lin (Fin.last N) * (z (0, 0) * z (0, 1)) +
        G (fun k => z (k.1.succ, k.2) + (M k).lin (Fin.last N) * (z (0, 0) * z (0, 1))),
      fun x => ?_⟩
    simp only [eval, h, Affine.eval_snoc, Fin.cases_zero, Fin.cases_succ, Matrix.cons_val_zero,
      Matrix.cons_val_one, Prod.mk.eta]
    ring

/-- **Structure.** A program with `s` AND gates is `ℓ₀ + G(m_1, …, m_{2s})` for affine forms
`ℓ₀, m_1, …, m_{2s}` of the inputs and some `G : (Fin (2s) → ZMod 2) → ZMod 2`. -/
theorem exists_affine_rep {N s : ℕ} (C : XorAndCircuit N s) :
    ∃ (ℓ₀ : Affine (Fin N)) (M : Fin (2 * s) → Affine (Fin N))
      (G : (Fin (2 * s) → ZMod 2) → ZMod 2),
      ∀ x, C.eval x = ℓ₀.eval x + G (fun k => (M k).eval x) := by
  obtain ⟨ℓ₀, M, G, h⟩ := exists_affine_rep_prod C
  let e : Fin s × Fin 2 ≃ Fin (2 * s) := finProdFinEquiv.trans (finCongr (Nat.mul_comm s 2))
  exact ⟨ℓ₀, fun k => M (e.symm k), fun z => G (fun p => z (e p)), fun x => by simp [h]⟩

/-- **(b).** A program with `s` AND gates has Fourier ℓ₁-norm at most `2^s`. -/
theorem l1_eval_le {N s : ℕ} (C : XorAndCircuit N s) : l1 (fun x => sgn (C.eval x)) ≤ 2 ^ s := by
  obtain ⟨ℓ₀, M, G, h⟩ := exists_affine_rep C
  rw [show (fun x => sgn (C.eval x)) = fun x => sgn (ℓ₀.eval x + G (fun k => (M k).eval x)) from
    funext fun x => by rw [h]]
  exact l1_affine_comp_le_two_pow ℓ₀ M G

end XorAndCircuit

/-! ### Inner-product parities -/

section InnerProduct

variable {v : ℕ}

/-- A character has absolute value `1`. -/
theorem abs_chi {ι : Type*} [Fintype ι] (α x : ι → ZMod 2) : |chi α x| = 1 := abs_sgn _

/-- A character on `F₂^(v+v)`, read at `(x, r)`, splits into a character of `x` and one of `r`. -/
theorem chi_append (γ : Fin (v + v) → ZMod 2) (x r : Fin v → ZMod 2) :
    chi γ (Fin.append x r) =
      chi (fun i => γ (Fin.castAdd v i)) x * chi (fun i => γ (Fin.natAdd v i)) r := by
  simp only [chi, dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right, sgn_add]

/-- The correlation, at a fixed `x`, of `f(x, ·)` with the parity `r ↦ x ⬝ r`:
`2^(-v) ∑ r, (-1)^(f(x, r) + x ⬝ r)`. -/
noncomputable def corr (f : (Fin (v + v) → ZMod 2) → ZMod 2) (x : Fin v → ZMod 2) : ℝ :=
  (2 ^ v)⁻¹ * ∑ r, sgn (f (Fin.append x r) + x ⬝ᵥ r)

/-- The score `2^(-v) ∑ x, |corr_x(f)|`. -/
noncomputable def score (f : (Fin (v + v) → ZMod 2) → ZMod 2) : ℝ :=
  (2 ^ v)⁻¹ * ∑ x, |corr f x|

/-- Every correlation is at most `1` in absolute value. -/
theorem abs_corr_le_one (f : (Fin (v + v) → ZMod 2) → ZMod 2) (x : Fin v → ZMod 2) :
    |corr f x| ≤ 1 := by
  have h2 : (0 : ℝ) < 2 ^ v := by positivity
  rw [corr, abs_mul, abs_inv, abs_of_pos h2, inv_mul_le_iff₀ h2, mul_one]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp [ZMod.card]

/-- The trivial bound `score ≤ 1`. -/
theorem score_le_one (f : (Fin (v + v) → ZMod 2) → ZMod 2) : score f ≤ 1 := by
  have h2 : (0 : ℝ) < 2 ^ v := by positivity
  rw [score, inv_mul_le_iff₀ h2, mul_one]
  refine (sum_le_sum fun x _ => abs_corr_le_one f x).trans ?_
  simp [ZMod.card]

/-- The correlation in Fourier terms: `corr_x = ∑_{(α, β), β = x} F̂(α, β) χ_α(x)`. -/
theorem corr_eq_sum_coeff (f : (Fin (v + v) → ZMod 2) → ZMod 2) (x : Fin v → ZMod 2) :
    corr f x = ∑ γ, coeff (fun y => sgn (f y)) γ * chi (fun i => γ (Fin.castAdd v i)) x *
      (if (fun i => γ (Fin.natAdd v i)) = x then 1 else 0) := by
  set F : (Fin (v + v) → ZMod 2) → ℝ := fun y => sgn (f y)
  have h2 : (2 : ℝ) ^ v ≠ 0 := by positivity
  have hinv : ∀ y, sgn (f y) = ∑ γ, coeff F γ * chi γ y := fun y => inversion F y
  calc corr f x
      = (2 ^ v)⁻¹ * ∑ r, ∑ γ, coeff F γ * chi γ (Fin.append x r) * chi x r := by
        simp_rw [corr, sgn_add, hinv, sum_mul]
        rfl
    _ = ∑ γ, coeff F γ * chi (fun i => γ (Fin.castAdd v i)) x *
          ((2 ^ v)⁻¹ * ∑ r, chi (fun i => γ (Fin.natAdd v i)) r * chi x r) := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun γ _ => ?_
        simp_rw [chi_append, mul_sum]
        refine sum_congr rfl fun r _ => ?_
        ring
    _ = _ := by
        simp_rw [sum_chi_mul_chi, Fintype.card_fin]
        refine sum_congr rfl fun γ _ => ?_
        split_ifs
        · field_simp
        · simp

/-- **Score versus Fourier ℓ₁-norm:** `∑ x, |corr_x(f)| ≤ ∑ γ, |F̂(γ)|`. -/
theorem sum_abs_corr_le_l1 (f : (Fin (v + v) → ZMod 2) → ZMod 2) :
    ∑ x, |corr f x| ≤ l1 (fun y => sgn (f y)) := by
  set F : (Fin (v + v) → ZMod 2) → ℝ := fun y => sgn (f y)
  calc ∑ x, |corr f x|
      ≤ ∑ x, ∑ γ, |coeff F γ| * (if (fun i => γ (Fin.natAdd v i)) = x then 1 else 0) := by
        refine sum_le_sum fun x _ => ?_
        rw [corr_eq_sum_coeff]
        refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun γ _ => ?_)
        rw [abs_mul, abs_mul, abs_chi, mul_one]
        split_ifs <;> simp [F]
    _ = l1 F := by
        rw [sum_comm, l1]
        simp_rw [← mul_sum, sum_ite_eq, mem_univ, ite_true, mul_one]

/-- `score f ≤ 2^(-v) ∑ γ, |F̂(γ)|`. -/
theorem score_le_l1 (f : (Fin (v + v) → ZMod 2) → ZMod 2) :
    score f ≤ (2 ^ v)⁻¹ * l1 (fun y => sgn (f y)) :=
  mul_le_mul_of_nonneg_left (sum_abs_corr_le_l1 f) (by positivity)

/-- **(c) for any `f = ℓ₀ + G ∘ M`**, with `M` a family of affine forms indexed by `κ`:
`(2^v · score f)^2 ≤ 2^|κ|`. -/
theorem score_affine_comp_sq_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ℓ₀ : Affine (Fin (v + v))) (M : κ → Affine (Fin (v + v))) (G : (κ → ZMod 2) → ZMod 2) :
    (2 ^ v * score (fun y => ℓ₀.eval y + G (fun k => (M k).eval y))) ^ 2 ≤
      2 ^ Fintype.card κ := by
  refine le_trans (pow_le_pow_left₀ (by unfold score; positivity) ?_ 2)
    (l1_affine_comp_sq_le ℓ₀ M G)
  have h2 : (2 : ℝ) ^ v ≠ 0 := by positivity
  rw [score, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
  exact sum_abs_corr_le_l1 _

/-- **(c) Upper bound.** A program with `t` AND gates on the input `(x, r)` has
`score ≤ min 1 (2^t / 2^v)`. -/
theorem XorAndCircuit.score_le {t : ℕ} (C : XorAndCircuit (v + v) t) :
    score C.eval ≤ min 1 (2 ^ t / 2 ^ v) := by
  refine le_min (score_le_one _) ((score_le_l1 _).trans ?_)
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left C.l1_eval_le (by positivity)

end InnerProduct

/-! ### Inner-product programs -/

namespace XorAndCircuit

/-- The program whose gate `j` computes `u j ∧ w j`, for affine forms `u j, w j` of the inputs,
and whose output is `ℓ + ∑ j, c j (u j ∧ w j)`. -/
def prodSum : {N t : ℕ} → (Fin t → Affine (Fin N)) → (Fin t → Affine (Fin N)) →
    (Fin t → ZMod 2) → Affine (Fin N) → XorAndCircuit N t
  | _, 0, _, _, _, ℓ => out ℓ
  | _, _ + 1, u, w, c, ℓ => gate (u 0) (w 0)
      (prodSum (fun j => (u j.succ).snocCoeff 0) (fun j => (w j.succ).snocCoeff 0)
        (fun j => c j.succ) (ℓ.snocCoeff (c 0)))

/-- `prodSum u w c ℓ` computes `ℓ + ∑ j, c j (u j ∧ w j)`. -/
theorem eval_prodSum : ∀ {N t : ℕ} (u w : Fin t → Affine (Fin N)) (c : Fin t → ZMod 2)
    (ℓ : Affine (Fin N)) (x : Fin N → ZMod 2),
    (prodSum u w c ℓ).eval x = ℓ.eval x + ∑ j, c j * ((u j).eval x * (w j).eval x)
  | _, 0, u, w, c, ℓ, x => by simp [prodSum, eval]
  | _, t + 1, u, w, c, ℓ, x => by
    rw [prodSum, eval, eval_prodSum, Fin.sum_univ_succ]
    simp only [Affine.eval_snocCoeff, zero_mul, add_zero]
    ring

/-- First operand of gate `j` of the inner-product program: `x_j`, or `0` when `j ≥ v`. -/
def xForm (v j : ℕ) : Affine (Fin (v + v)) :=
  if h : j < v then Affine.var (Fin.castAdd v ⟨j, h⟩) else Affine.zero

/-- Second operand of gate `j` of the inner-product program: `r_j`, or `0` when `j ≥ v`. -/
def rForm (v j : ℕ) : Affine (Fin (v + v)) :=
  if h : j < v then Affine.var (Fin.natAdd v ⟨j, h⟩) else Affine.zero

/-- **The inner-product program** with `t` AND gates on the input `(x, r)`: gate `j` computes
`x_j ∧ r_j` (a dummy `0 ∧ 0` when `j ≥ v`), and the output is the XOR of all gates, i.e.
`⊕_{i < min t v} x_i r_i`. -/
def ipCirc (v t : ℕ) : XorAndCircuit (v + v) t :=
  prodSum (fun j => xForm v j) (fun j => rForm v j) (fun _ => 1) Affine.zero

/-- `ipCirc v t` computes `⊕_{i < t} x_i r_i` on the input `Fin.append x r`. -/
theorem eval_ipCirc (v t : ℕ) (x r : Fin v → ZMod 2) :
    (ipCirc v t).eval (Fin.append x r) = ∑ i : Fin v, if (i : ℕ) < t then x i * r i else 0 := by
  set P : ℕ → ZMod 2 := fun n =>
    (xForm v n).eval (Fin.append x r) * (rForm v n).eval (Fin.append x r)
  have hP : ∀ n, v ≤ n → P n = 0 := fun n hn => by
    simp [P, xForm, show ¬n < v by omega]
  have hPi : ∀ i : Fin v, P i = x i * r i := fun i => by
    simp only [P, xForm, rForm, i.isLt, ↓reduceDIte, Affine.eval_var, Fin.eta, Fin.append_left,
      Fin.append_right]
  rw [ipCirc, eval_prodSum, Affine.eval_zero, zero_add]
  simp only [one_mul]
  rw [show (∑ j : Fin t, (xForm v j).eval (Fin.append x r) * (rForm v j).eval (Fin.append x r))
      = ∑ j : Fin t, P j from rfl, Fin.sum_univ_eq_sum_range P t]
  simp_rw [← hPi]
  rw [Fin.sum_univ_eq_sum_range (fun n => if n < t then P n else 0) v]
  have hmin : range (min t v) ⊆ range t := range_subset_range.mpr (min_le_left t v)
  have hmin' : range (min t v) ⊆ range v := range_subset_range.mpr (min_le_right t v)
  rw [← sum_subset hmin fun n hn hn' => hP n (by simp at hn hn'; omega),
    ← sum_subset hmin' fun n hn hn' => by simp at hn hn'; simp [show ¬n < t by omega]]
  exact sum_congr rfl fun n hn => by simp at hn; simp [show n < t by omega]

end XorAndCircuit

/-! ### The inner-product programs are optimal -/

section Optimal

open XorAndCircuit

variable {v : ℕ}

/-- Every bit is its own negative. -/
theorem add_self_zmod (a : ZMod 2) : a + a = 0 := by
  rcases zmod_two_cases a with rfl | rfl <;> rfl

/-- The coordinates of `x` that `ipCirc v t` does not read: `x_i` for `i ≥ t`, `0` for `i < t`. -/
def highPart (t : ℕ) (x : Fin v → ZMod 2) : Fin v → ZMod 2 :=
  fun i => if (i : ℕ) < t then 0 else x i

/-- `highPart t x = 0` iff `x_i = 0` for all `i ≥ t`. -/
theorem highPart_eq_zero_iff (t : ℕ) (x : Fin v → ZMod 2) :
    highPart t x = 0 ↔ ∀ i : Fin v, t ≤ (i : ℕ) → x i = 0 := by
  simp only [funext_iff, highPart, Pi.zero_apply]
  refine forall_congr' fun i => ?_
  by_cases h : (i : ℕ) < t
  · simp [h, show ¬t ≤ (i : ℕ) by omega]
  · simp [h, show t ≤ (i : ℕ) by omega]

/-- **(d), pointwise.** `ipCirc v t` is perfect (`corr_x = 1`) when `x_i = 0` for all `i ≥ t`;
otherwise its XOR with `x ⬝ r` is a nonzero linear function of `r`, and `corr_x = 0`. -/
theorem corr_ipCirc (v t : ℕ) (x : Fin v → ZMod 2) :
    corr (ipCirc v t).eval x = if ∀ i : Fin v, t ≤ (i : ℕ) → x i = 0 then 1 else 0 := by
  have h2 : (2 : ℝ) ^ v ≠ 0 := by positivity
  have hsum : ∀ r, (ipCirc v t).eval (Fin.append x r) + x ⬝ᵥ r = highPart t x ⬝ᵥ r := by
    intro r
    rw [eval_ipCirc, dotProduct, dotProduct, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [highPart]
    split_ifs <;> simp [add_self_zmod]
  rw [corr]
  simp_rw [hsum]
  rw [sum_sgn_dot, Fintype.card_fin]
  by_cases hx : highPart t x = 0
  · rw [ite_eq_left hx, ite_eq_left ((highPart_eq_zero_iff t x).mp hx), inv_mul_cancel₀ h2]
  · rw [ite_eq_right hx, ite_eq_right (mt (highPart_eq_zero_iff t x).mpr hx), mul_zero]

/-- The number of `x ∈ F₂^v` with `x_i = 0` for all `i ≥ t` is `2^(min t v)`. -/
theorem sum_indicator_low (v t : ℕ) :
    ∑ x : Fin v → ZMod 2, (if ∀ i : Fin v, t ≤ (i : ℕ) → x i = 0 then (1 : ℝ) else 0) =
      2 ^ min t v := by
  calc _ = ∑ x : Fin v → ZMod 2, ∏ i : Fin v, (if t ≤ (i : ℕ) → x i = 0 then (1 : ℝ) else 0) := by
          refine sum_congr rfl fun x _ => ?_
          rw [prod_boole]
          simp
    _ = ∏ i : Fin v, ∑ b : ZMod 2, (if t ≤ (i : ℕ) → b = 0 then (1 : ℝ) else 0) :=
          (Fintype.prod_sum fun (i : Fin v) (b : ZMod 2) =>
            if t ≤ (i : ℕ) → b = 0 then (1 : ℝ) else 0).symm
    _ = ∏ i : Fin v, (if (i : ℕ) < t then 2 else 1 : ℝ) := by
          refine prod_congr rfl fun i _ => ?_
          rw [show (univ : Finset (ZMod 2)) = {0, 1} from rfl, sum_pair (by decide)]
          by_cases h : (i : ℕ) < t
          · simp [h, show ¬t ≤ (i : ℕ) by omega]
            norm_num
          · simp [h, show t ≤ (i : ℕ) by omega]
    _ = ∏ n ∈ range v, (if n < t then 2 else 1 : ℝ) :=
          Fin.prod_univ_eq_prod_range (fun n => if n < t then (2 : ℝ) else 1) v
    _ = 2 ^ min t v := by
          rw [prod_ite, prod_const, prod_const_one, mul_one]
          congr 1
          rw [show {n ∈ range v | n < t} = range (min t v) by ext n; simp; omega, card_range]

/-- The score of the inner-product program: `2^(min t v) / 2^v`. -/
theorem score_ipCirc_eq (v t : ℕ) : score (ipCirc v t).eval = 2 ^ min t v / 2 ^ v := by
  rw [score, div_eq_inv_mul]
  congr 1
  simp_rw [corr_ipCirc, apply_ite abs, abs_one, abs_zero]
  exact sum_indicator_low v t

/-- **(d) Equality.** For `t ≤ v`, the program `⊕_{i<t} x_i r_i` with `t` AND gates has
score exactly `2^t / 2^v`. -/
theorem score_ipCirc_of_le {v t : ℕ} (h : t ≤ v) : score (ipCirc v t).eval = 2 ^ t / 2 ^ v := by
  rw [score_ipCirc_eq, min_eq_left h]

/-- **(d)** for `t ≥ v`: the full inner product (padded with dummy gates) scores `1`. -/
theorem score_ipCirc_of_ge {v t : ℕ} (h : v ≤ t) : score (ipCirc v t).eval = 1 := by
  rw [score_ipCirc_eq, min_eq_right h, div_self (by positivity)]

/-- **(d)**, both cases: `score (ipCirc v t) = min 1 (2^t / 2^v)`. -/
theorem score_ipCirc (v t : ℕ) : score (ipCirc v t).eval = min 1 (2 ^ t / 2 ^ v) := by
  rcases le_total t v with h | h
  · rw [score_ipCirc_of_le h, min_eq_right
      (div_le_one_of_le₀ (pow_le_pow_right₀ one_le_two h) (by positivity))]
  · rw [score_ipCirc_of_ge h, min_eq_left
      ((one_le_div₀ (by positivity)).mpr (pow_le_pow_right₀ one_le_two h))]

/-- **(e).** Over programs with `t` AND gates on the input `(x, r) ∈ F₂^v × F₂^v`, the
maximum score is exactly `min 1 (2^t / 2^v)`: the upper bound (c) holds for every program
and `ipCirc v t` attains it (d). -/
theorem isGreatest_score (v t : ℕ) :
    IsGreatest {σ | ∃ C : XorAndCircuit (v + v) t, score C.eval = σ} (min 1 (2 ^ t / 2 ^ v)) :=
  ⟨⟨ipCirc v t, score_ipCirc v t⟩, by rintro σ ⟨C, rfl⟩; exact C.score_le⟩

/-- `2^t / 2^v = 2^(t - v)` with an integer exponent. -/
theorem two_pow_div_two_pow (t v : ℕ) : (2 : ℝ) ^ t / 2 ^ v = 2 ^ ((t : ℤ) - v) := by
  rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]

end Optimal

end AndFourier
