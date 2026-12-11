import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Order.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Lindsey's lemma: inner product mod 2 has small discrepancy on every rectangle

Formalises the orthogonality of the Sylvester–Hadamard matrix, its operator-norm bound, and
Lindsey's lemma bounding the correlation of inner product mod 2 with any combinatorial
rectangle, together with a robust form for functions that agree with inner product on all but
`e` pairs.

Setting. `Cube k = Fin k → Bool`. `ip x y` is the parity of `#{i | x i ∧ y i}`, and
`h x y = (-1)^(ip x y)`, valued in any commutative ring. `xorV y y'` is the coordinatewise xor
and `zeroV` the all-`false` vector.

Main results
1. Orthogonality. `h_eq_prod`: `h x y = ∏ i, (-1)^(x i ∧ y i)`; `h_mul_h`:
   `h x y * h x y' = h x (xorV y y')`; `sum_h`: `∑ x, h x w = 2^k` if `w = zeroV` and `0`
   otherwise; `sum_h_mul_h`: `∑ x, h x y * h x y' = 2^k` if `y = y'` and `0` otherwise.
2. Operator norm. `sq_sum_le`: over any ordered commutative ring,
   `(∑ x, ∑ y, a x * b y * h x y)^2 ≤ 2^k * (∑ x, a x^2) * ∑ y, b y^2`; `sq_sum_le_real`: the
   same over `ℝ`.
3. Lindsey's lemma. `lindsey`: `(∑ x ∈ S, ∑ y ∈ T, h x y)^2 ≤ 2^k * #S * #T` over `ℤ`.
4. Corollary. `lindsey_cube`: `(∑ x ∈ S, ∑ y ∈ T, h x y)^2 ≤ 2^(3k)`, i.e. the normalised
   discrepancy `|∑_{S × T} h| / 4^k` is at most `2^(-k/2)`.
5. Robustness. `lindsey_robust`: if `f` differs from `ip` on at most `e` pairs, then
   `|∑ x ∈ S, ∑ y ∈ T, (-1)^(f x y)| ≤ ⌊√(2^(3k))⌋ + 2e`.
-/

namespace Lindsey

open Finset

variable {k : ℕ} {R : Type*} [CommRing R]

/-- The Boolean cube `{0,1}^k`. -/
abbrev Cube (k : ℕ) := Fin k → Bool

/-- Inner product mod 2: the parity of the number of coordinates where both vectors are set. -/
def ip (x y : Cube k) : Bool := decide (Odd #{i | x i && y i})

/-- The `±1` Hadamard entry `(-1)^(ip x y)`, in any commutative ring. -/
def h (x y : Cube k) : R := if ip x y then -1 else 1

/-- Coordinatewise xor of two vectors. -/
def xorV (y y' : Cube k) : Cube k := fun i => xor (y i) (y' i)

/-- The all-`false` vector. -/
def zeroV : Cube k := fun _ => false

/-! ### Orthogonality -/

/-- `h` is a product of one sign per coordinate. -/
theorem h_eq_prod (x y : Cube k) :
    (h x y : R) = ∏ i, (if x i && y i then -1 else 1 : R) := by
  rw [prod_ite, prod_const, prod_const_one, mul_one, h, ip]
  rcases Nat.even_or_odd #{i | x i && y i} with hc | hc
  · rw [hc.neg_one_pow, ite_eq_right (by rw [decide_eq_true_eq]; exact Nat.not_odd_iff_even.mpr hc)]
  · rw [hc.neg_one_pow, ite_eq_left (decide_eq_true hc)]

/-- Multiplicativity in the second argument: `h x y * h x y' = h x (y ⊕ y')`. -/
theorem h_mul_h (x y y' : Cube k) : (h x y : R) * h x y' = h x (xorV y y') := by
  rw [h_eq_prod, h_eq_prod, h_eq_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  unfold xorV
  cases x i <;> cases y i <;> cases y' i <;> simp

/-- The character sum: `∑ x, h x w` is `2^k` at `w = 0` and vanishes elsewhere. -/
theorem sum_h (w : Cube k) : ∑ x, (h x w : R) = if w = zeroV then 2 ^ k else 0 := by
  have key : ∑ x, (h x w : R) = ∏ i, (if w i then 0 else 2 : R) := by
    simp_rw [h_eq_prod]
    rw [← Fintype.prod_sum (fun i b => (if b && w i then -1 else 1 : R))]
    refine prod_congr rfl fun i _ => ?_
    cases w i <;> norm_num
  rw [key]
  split_ifs with hw
  · simp [hw, zeroV]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    simp only [zeroV, ne_eq, Bool.not_eq_false] at hi
    exact prod_eq_zero (mem_univ i) (by simp [hi])

/-- Orthogonality of the rows of the Hadamard matrix. -/
theorem sum_h_mul_h (y y' : Cube k) :
    ∑ x, (h x y : R) * h x y' = if y = y' then 2 ^ k else 0 := by
  simp_rw [h_mul_h, sum_h]
  congr 1
  simp [xorV, zeroV, funext_iff]

/-! ### Operator norm -/

/-- The bilinear form of `h` has operator norm `2^(k/2)`, over any ordered commutative ring. -/
theorem sq_sum_le [LinearOrder R] [IsStrictOrderedRing R] (a b : Cube k → R) :
    (∑ x, ∑ y, a x * b y * h x y) ^ 2 ≤ 2 ^ k * (∑ x, a x ^ 2) * ∑ y, b y ^ 2 := by
  have hB : ∑ x, (∑ y, b y * h x y) ^ 2 = 2 ^ k * ∑ y, b y ^ 2 := by
    calc ∑ x, (∑ y, b y * h x y) ^ 2
        = ∑ x, ∑ y, ∑ y', b y * b y' * ((h x y : R) * h x y') := by
          refine sum_congr rfl fun x _ => ?_
          rw [sq, sum_mul_sum]
          refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
          ring
      _ = ∑ y, ∑ y', b y * b y' * ∑ x, (h x y : R) * h x y' := by
          rw [sum_comm]
          refine sum_congr rfl fun y _ => ?_
          rw [sum_comm]
          simp_rw [mul_sum]
      _ = ∑ y, 2 ^ k * b y ^ 2 := by
          refine sum_congr rfl fun y _ => ?_
          simp_rw [sum_h_mul_h, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
          ring
      _ = 2 ^ k * ∑ y, b y ^ 2 := by rw [mul_sum]
  calc (∑ x, ∑ y, a x * b y * h x y) ^ 2 = (∑ x, a x * ∑ y, b y * h x y) ^ 2 := by
        simp_rw [mul_sum, mul_assoc]
    _ ≤ (∑ x, a x ^ 2) * ∑ x, (∑ y, b y * h x y) ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
    _ = 2 ^ k * (∑ x, a x ^ 2) * ∑ y, b y ^ 2 := by rw [hB]; ring

/-- The operator-norm bound over `ℝ`. -/
theorem sq_sum_le_real (a b : Cube k → ℝ) :
    (∑ x, ∑ y, a x * b y * h x y) ^ 2 ≤ 2 ^ k * (∑ x, a x ^ 2) * ∑ y, b y ^ 2 :=
  sq_sum_le a b

/-! ### Lindsey's lemma -/

/-- **Lindsey's lemma.** The correlation of `h` with the rectangle `S × T`. -/
theorem lindsey (S T : Finset (Cube k)) :
    (∑ x ∈ S, ∑ y ∈ T, (h x y : ℤ)) ^ 2 ≤ 2 ^ k * #S * #T := by
  have := sq_sum_le (R := ℤ) (fun x => if x ∈ S then 1 else 0) (fun y => if y ∈ T then 1 else 0)
  simpa [ite_mul, sum_ite_mem] using this

/-- The number of points of the cube. -/
theorem card_cube : Fintype.card (Cube k) = 2 ^ k := by simp

/-- Lindsey's lemma on any rectangle, with the sizes bounded by `2^k`. -/
theorem lindsey_cube (S T : Finset (Cube k)) :
    (∑ x ∈ S, ∑ y ∈ T, (h x y : ℤ)) ^ 2 ≤ 2 ^ (3 * k) := by
  have hS : (#S : ℤ) ≤ 2 ^ k := by exact_mod_cast card_cube (k := k) ▸ card_le_univ S
  have hT : (#T : ℤ) ≤ 2 ^ k := by exact_mod_cast card_cube (k := k) ▸ card_le_univ T
  calc (∑ x ∈ S, ∑ y ∈ T, (h x y : ℤ)) ^ 2 ≤ 2 ^ k * #S * #T := lindsey S T
    _ ≤ 2 ^ k * 2 ^ k * 2 ^ k := by gcongr
    _ = 2 ^ (3 * k) := by ring

/-! ### Robustness -/

/-- One entry of the perturbed sign matrix differs from `h` by `2` or `0`. -/
theorem abs_sign_sub_h (f : Cube k → Cube k → Bool) (x y : Cube k) :
    |(if f x y then -1 else 1 : ℤ) - h x y| = if f x y ≠ ip x y then 2 else 0 := by
  unfold h
  cases f x y <;> cases ip x y <;> norm_num

/-- Lindsey's lemma for a function that differs from `ip` on at most `e` pairs. -/
theorem lindsey_robust (f : Cube k → Cube k → Bool) (e : ℕ)
    (hf : #{p : Cube k × Cube k | f p.1 p.2 ≠ ip p.1 p.2} ≤ e) (S T : Finset (Cube k)) :
    |∑ x ∈ S, ∑ y ∈ T, (if f x y then -1 else 1 : ℤ)| ≤ Int.sqrt (2 ^ (3 * k)) + 2 * e := by
  set L := ∑ x ∈ S, ∑ y ∈ T, (h x y : ℤ)
  set D := ∑ x ∈ S, ∑ y ∈ T, (if f x y then -1 else 1 : ℤ)
  have hL : |L| ≤ Int.sqrt (2 ^ (3 * k)) :=
    (Int.abs_le_sqrt_iff_sq_le (by positivity)).2 (lindsey_cube S T)
  have hDL : |D - L| ≤ 2 * e := by
    have hsub : D - L = ∑ x ∈ S, ∑ y ∈ T, ((if f x y then -1 else 1 : ℤ) - h x y) := by
      simp only [D, L, ← sum_sub_distrib]
    calc |D - L| ≤ ∑ x ∈ S, ∑ y ∈ T, |(if f x y then -1 else 1 : ℤ) - h x y| := by
          rw [hsub]
          exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => abs_sum_le_sum_abs _ _)
      _ ≤ ∑ x, ∑ y, |(if f x y then -1 else 1 : ℤ) - h x y| := by
          refine (sum_le_sum fun x _ => ?_).trans
            (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun x _ _ => ?_)
          · exact sum_le_sum_of_subset_of_nonneg (subset_univ T) fun y _ _ => abs_nonneg _
          · exact sum_nonneg fun y _ => abs_nonneg _
      _ = ∑ p : Cube k × Cube k, (if f p.1 p.2 ≠ ip p.1 p.2 then 2 else 0 : ℤ) := by
          rw [← Fintype.sum_prod_type']
          simp_rw [abs_sign_sub_h]
      _ = 2 * #{p : Cube k × Cube k | f p.1 p.2 ≠ ip p.1 p.2} := by
          rw [sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]
      _ ≤ 2 * e := by gcongr
  have := abs_sub_abs_le_abs_sub D L
  linarith

end Lindsey
