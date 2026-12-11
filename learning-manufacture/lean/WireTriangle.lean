import Mathlib.GroupTheory.SpecificGroups.Alternating

/-! # The wire triangle over `A₅`: pairwise completions without a global one

Formalises the completion rule for a wire `a⁻¹` between two sides of a constraint, and a
three-constraint system over `A₅ = alternatingGroup (Fin 5)` whose constraints are pairwise
solvable but not jointly solvable, next to a twin system that is jointly solvable.

Setting. `G` is a group. `sols us Us I` is the finite set `W(us, Us, I)` of the pairs
`(a, b) : G × G` with `a * us i * b = Us i` for every `i ∈ I`, for `us Us : Fin 3 → G` and
`I : Finset (Fin 3)`. In `A₅` (0-indexed points), `x = (0 1)(2 3)` and `y = (0 2)(1 3)`; the
inputs are `us = (1, x, y)`, the triangle targets `tri = (1, y, x)` and the twin targets
`twin = (1, y, x y)`. The same points in `S₅ = Equiv.Perm (Fin 5)` are `xPerm`, `yPerm`, with
`usPerm = (1, xPerm, yPerm)` and `triPerm = (1, yPerm, xPerm)`.

Main results
1. The completion rule, for every group. `completion_iff`:
   `P₁ a⁻¹ Q₁ = P₂ a⁻¹ Q₂ ↔ a (P₂⁻¹ P₁) a⁻¹ = Q₂ Q₁⁻¹`; `exists_completion_iff`: a completion
   exists iff `P₂⁻¹ P₁` and `Q₂ Q₁⁻¹` are conjugate; `card_conj_eq`: for finite `G`, the number
   of `a` with `a g a⁻¹ = h` is `|C(g)|` if `g`, `h` are conjugate and `0` otherwise (through
   `conj_eq_iff_comm`: given `c g c⁻¹ = h`, `a g a⁻¹ = h` iff `c⁻¹ a ∈ C(g)`);
   `card_completion_eq`: the number of completions is `|C(P₂⁻¹ P₁)|` or `0`.
2. Elimination of `b`. `mul_mul_eq_iff`: `a u b = U ↔ b = u⁻¹ a⁻¹ U`; `card_sols_eq`: for
   `i ∈ I`, `|W(us, Us, I)|` is the number of `a` solving all of `I` with `b = us_i⁻¹ a⁻¹ Us_i`.
3. The structural reason. `mem_centralizer_xy`, `centralizer_xy`: the centralizer of `x y` in
   `A₅` is `{1, x, y, x y}`; `not_exists_swap`: no `a ∈ A₅` swaps `x` and `y` under conjugation.
4. The triangle. `card_tri_01`, `card_tri_02`, `card_tri_12`: `|W| = 4` on each pair of
   constraints; `sols_tri_global`, `card_tri_global`: `W = ∅` on all three.
5. The twin. `card_twin_01`, `card_twin_02`, `card_twin_12`: `|W| = 4` on each pair;
   `card_twin_global`: `|W| = 4` on all three.
6. The sign in `S₅`. `card_triPerm_01`, `card_triPerm_02`, `card_triPerm_12`: `|W| = 8` on each
   pair; `card_triPerm_global`: `|W| = 4` on all three; `filter_swap_perm`: the permutations
   swapping `x` and `y` under conjugation are the coset `(1 2) V`, `V = {1, x, y, x y}`;
   `sign_of_swap_perm`: all of them are odd; `sign_of_mem_triPerm_global`: every global
   solution `(a, b)` has `sign a = -1`, so none lies in `A₅`.
-/

namespace WireTriangle

open Finset Equiv

section General

variable {G : Type*} [Group G]

/-- The solution set `W(us, Us, I)`: the pairs `(a, b)` with `a * us i * b = Us i` for all
`i ∈ I`. -/
def sols [Fintype G] [DecidableEq G] (us Us : Fin 3 → G) (I : Finset (Fin 3)) :
    Finset (G × G) :=
  univ.filter fun p => ∀ i ∈ I, p.1 * us i * p.2 = Us i

/-- The completion rule: the two sides agree through the wire `a⁻¹` iff `a` conjugates
`P₂⁻¹ P₁` to `Q₂ Q₁⁻¹`. -/
theorem completion_iff (P₁ Q₁ P₂ Q₂ a : G) :
    P₁ * a⁻¹ * Q₁ = P₂ * a⁻¹ * Q₂ ↔ a * (P₂⁻¹ * P₁) * a⁻¹ = Q₂ * Q₁⁻¹ := by
  constructor
  · intro h
    calc a * (P₂⁻¹ * P₁) * a⁻¹ = a * P₂⁻¹ * (P₁ * a⁻¹ * Q₁) * Q₁⁻¹ := by group
      _ = a * P₂⁻¹ * (P₂ * a⁻¹ * Q₂) * Q₁⁻¹ := by rw [h]
      _ = Q₂ * Q₁⁻¹ := by group
  · intro h
    calc P₁ * a⁻¹ * Q₁ = P₂ * a⁻¹ * (a * (P₂⁻¹ * P₁) * a⁻¹) * Q₁ := by group
      _ = P₂ * a⁻¹ * (Q₂ * Q₁⁻¹) * Q₁ := by rw [h]
      _ = P₂ * a⁻¹ * Q₂ := by group

/-- A completion exists iff `P₂⁻¹ P₁` and `Q₂ Q₁⁻¹` are conjugate. -/
theorem exists_completion_iff (P₁ Q₁ P₂ Q₂ : G) :
    (∃ a, P₁ * a⁻¹ * Q₁ = P₂ * a⁻¹ * Q₂) ↔ IsConj (P₂⁻¹ * P₁) (Q₂ * Q₁⁻¹) := by
  simp only [completion_iff, isConj_iff]

/-- Given one conjugator `c` of `g` to `h`, the conjugators are the `a` with `c⁻¹ a ∈ C(g)`. -/
theorem conj_eq_iff_comm {g h c : G} (hc : c * g * c⁻¹ = h) (a : G) :
    a * g * a⁻¹ = h ↔ c⁻¹ * a * g = g * (c⁻¹ * a) := by
  subst hc
  constructor
  · intro e
    calc c⁻¹ * a * g = c⁻¹ * (a * g * a⁻¹) * a := by group
      _ = c⁻¹ * (c * g * c⁻¹) * a := by rw [e]
      _ = g * (c⁻¹ * a) := by group
  · intro e
    calc a * g * a⁻¹ = c * (c⁻¹ * a * g) * a⁻¹ := by group
      _ = c * (g * (c⁻¹ * a)) * a⁻¹ := by rw [e]
      _ = c * g * c⁻¹ := by group

open Classical in
/-- The count `N(g, h)` of conjugators of `g` to `h` is `|C(g)|` if `g` and `h` are conjugate,
and `0` otherwise (orbit–stabilizer for the conjugation action). -/
theorem card_conj_eq [Fintype G] [DecidableEq G] (g h : G) :
    (univ.filter fun a : G => a * g * a⁻¹ = h).card =
      if IsConj g h then Nat.card (Subgroup.centralizer ({g} : Set G)) else 0 := by
  split_ifs with hgh
  · obtain ⟨c, hc⟩ := isConj_iff.mp hgh
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_congr
      { toFun := fun a => ⟨c⁻¹ * a, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
        invFun := fun k => ⟨c * k, ?_⟩
        left_inv := fun a => ?_
        right_inv := fun k => ?_ }
    · have ha := a.2
      simp only [mem_filter, mem_univ, true_and] at ha
      exact (conj_eq_iff_comm hc a).mp ha
    · simp only [mem_filter, mem_univ, true_and, conj_eq_iff_comm hc, inv_mul_cancel_left]
      exact Subgroup.mem_centralizer_singleton_iff.mp k.2
    · simp only [mul_inv_cancel_left]
    · simp only [inv_mul_cancel_left]
  · refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun a _ ha => hgh ?_)
    exact isConj_iff.mpr ⟨a, ha⟩

open Classical in
/-- The number of completions `a` is `|C(P₂⁻¹ P₁)|` if `P₂⁻¹ P₁` and `Q₂ Q₁⁻¹` are conjugate,
and `0` otherwise. -/
theorem card_completion_eq [Fintype G] [DecidableEq G] (P₁ Q₁ P₂ Q₂ : G) :
    (univ.filter fun a : G => P₁ * a⁻¹ * Q₁ = P₂ * a⁻¹ * Q₂).card =
      if IsConj (P₂⁻¹ * P₁) (Q₂ * Q₁⁻¹) then
        Nat.card (Subgroup.centralizer ({P₂⁻¹ * P₁} : Set G)) else 0 := by
  simp only [completion_iff, card_conj_eq]

/-- One constraint determines `b` from `a`. -/
theorem mul_mul_eq_iff (a u b U : G) : a * u * b = U ↔ b = u⁻¹ * a⁻¹ * U := by
  constructor
  · rintro rfl
    group
  · rintro rfl
    group

/-- Elimination of `b` through a constraint `i ∈ I`: `|W(us, Us, I)|` is the number of `a`
solving every constraint of `I` with `b = us_i⁻¹ a⁻¹ Us_i`. -/
theorem card_sols_eq [Fintype G] [DecidableEq G] (us Us : Fin 3 → G) {I : Finset (Fin 3)}
    {i : Fin 3} (hi : i ∈ I) :
    (sols us Us I).card =
      (univ.filter fun a : G => ∀ j ∈ I, a * us j * ((us i)⁻¹ * a⁻¹ * Us i) = Us j).card := by
  refine card_nbij' Prod.fst (fun a => (a, (us i)⁻¹ * a⁻¹ * Us i)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [sols, mem_coe, mem_filter, mem_univ, true_and] at hp ⊢
    rwa [← (mul_mul_eq_iff a (us i) b (Us i)).mp (hp i hi)]
  · intro a ha
    simpa only [sols, mem_coe, mem_filter, mem_univ, true_and] using ha
  · rintro ⟨a, b⟩ hp
    simp only [sols, mem_coe, mem_filter, mem_univ, true_and] at hp
    exact Prod.ext rfl ((mul_mul_eq_iff a (us i) b (Us i)).mp (hp i hi)).symm
  · intro a _
    rfl

end General

section Alternating

/-- The alternating group `A₅`. -/
abbrev A₅ := alternatingGroup (Fin 5)

/-- `x = (0 1)(2 3)` in `A₅`. -/
def x : A₅ := ⟨swap 0 1 * swap 2 3, Perm.mem_alternatingGroup.mpr (by decide)⟩

/-- `y = (0 2)(1 3)` in `A₅`. -/
def y : A₅ := ⟨swap 0 2 * swap 1 3, Perm.mem_alternatingGroup.mpr (by decide)⟩

/-- The inputs `us = (1, x, y)`. -/
def us : Fin 3 → A₅ := ![1, x, y]

/-- The triangle targets `(1, y, x)`. -/
def tri : Fin 3 → A₅ := ![1, y, x]

/-- The twin targets `(1, y, x y)`. -/
def twin : Fin 3 → A₅ := ![1, y, x * y]

/-- The centralizer of `x y` in `A₅` is `{1, x, y, x y}`, elementwise. -/
theorem mem_centralizer_xy (a : A₅) :
    a ∈ Subgroup.centralizer {x * y} ↔ a = 1 ∨ a = x ∨ a = y ∨ a = x * y := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  revert a
  decide

/-- The centralizer of `x y` in `A₅` is `{1, x, y, x y}`. -/
theorem centralizer_xy : (Subgroup.centralizer {x * y} : Set A₅) = {1, x, y, x * y} := by
  ext a
  simpa only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
    using mem_centralizer_xy a

/-- No `a ∈ A₅` swaps `x` and `y` under conjugation: such an `a` fixes `x y`, so it lies in
`{1, x, y, x y}`, each element of which fixes `x`. -/
theorem not_exists_swap : ¬ ∃ a : A₅, a * x * a⁻¹ = y ∧ a * y * a⁻¹ = x := by
  rintro ⟨a, h1, h2⟩
  have hc : a * (x * y) * a⁻¹ = x * y := by
    calc a * (x * y) * a⁻¹ = (a * x * a⁻¹) * (a * y * a⁻¹) := by group
      _ = x * y := by rw [h1, h2]; decide
  have hk : a ∈ Subgroup.centralizer {x * y} := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    calc a * (x * y) = a * (x * y) * a⁻¹ * a := by group
      _ = x * y * a := by rw [hc]
  rcases (mem_centralizer_xy a).mp hk with rfl | rfl | rfl | rfl <;> revert h1 <;> decide

/-- The triangle on the constraints `0, 1`: four solutions. -/
theorem card_tri_01 : (sols us tri {0, 1}).card = 4 := by
  rw [card_sols_eq us tri (i := 0) (by decide)]
  decide

/-- The triangle on the constraints `0, 2`: four solutions. -/
theorem card_tri_02 : (sols us tri {0, 2}).card = 4 := by
  rw [card_sols_eq us tri (i := 0) (by decide)]
  decide

/-- The triangle on the constraints `1, 2`: four solutions. -/
theorem card_tri_12 : (sols us tri {1, 2}).card = 4 := by
  rw [card_sols_eq us tri (i := 1) (by decide)]
  decide

/-- The triangle has no global solution: constraint `0` gives `b = a⁻¹`, and then `a` would
swap `x` and `y`. -/
theorem sols_tri_global : sols us tri {0, 1, 2} = ∅ := by
  refine filter_eq_empty_iff.mpr fun ⟨a, b⟩ _ hp => not_exists_swap ⟨a, ?_⟩
  have h0 : a * 1 * b = 1 := hp 0 (by decide)
  have h1 : a * x * b = y := hp 1 (by decide)
  have h2 : a * y * b = x := hp 2 (by decide)
  obtain rfl : b = a⁻¹ := eq_inv_of_mul_eq_one_right (by rwa [mul_one] at h0)
  exact ⟨h1, h2⟩

/-- The triangle on all three constraints: no solution. -/
theorem card_tri_global : (sols us tri {0, 1, 2}).card = 0 := by
  rw [sols_tri_global, card_empty]

/-- The twin on the constraints `0, 1`: four solutions. -/
theorem card_twin_01 : (sols us twin {0, 1}).card = 4 := by
  rw [card_sols_eq us twin (i := 0) (by decide)]
  decide

/-- The twin on the constraints `0, 2`: four solutions. -/
theorem card_twin_02 : (sols us twin {0, 2}).card = 4 := by
  rw [card_sols_eq us twin (i := 0) (by decide)]
  decide

/-- The twin on the constraints `1, 2`: four solutions. -/
theorem card_twin_12 : (sols us twin {1, 2}).card = 4 := by
  rw [card_sols_eq us twin (i := 1) (by decide)]
  decide

/-- The twin on all three constraints: four solutions. -/
theorem card_twin_global : (sols us twin {0, 1, 2}).card = 4 := by
  rw [card_sols_eq us twin (i := 0) (by decide)]
  decide

end Alternating

section Symmetric

/-- `x = (0 1)(2 3)` in `S₅`. -/
def xPerm : Perm (Fin 5) := swap 0 1 * swap 2 3

/-- `y = (0 2)(1 3)` in `S₅`. -/
def yPerm : Perm (Fin 5) := swap 0 2 * swap 1 3

/-- The inputs `(1, x, y)` in `S₅`. -/
def usPerm : Fin 3 → Perm (Fin 5) := ![1, xPerm, yPerm]

/-- The triangle targets `(1, y, x)` in `S₅`. -/
def triPerm : Fin 3 → Perm (Fin 5) := ![1, yPerm, xPerm]

/-- The triangle in `S₅` on the constraints `0, 1`: eight solutions. -/
theorem card_triPerm_01 : (sols usPerm triPerm {0, 1}).card = 8 := by
  rw [card_sols_eq usPerm triPerm (i := 0) (by decide)]
  decide

/-- The triangle in `S₅` on the constraints `0, 2`: eight solutions. -/
theorem card_triPerm_02 : (sols usPerm triPerm {0, 2}).card = 8 := by
  rw [card_sols_eq usPerm triPerm (i := 0) (by decide)]
  decide

/-- The triangle in `S₅` on the constraints `1, 2`: eight solutions. -/
theorem card_triPerm_12 : (sols usPerm triPerm {1, 2}).card = 8 := by
  rw [card_sols_eq usPerm triPerm (i := 1) (by decide)]
  decide

/-- The triangle in `S₅` on all three constraints: four solutions. -/
theorem card_triPerm_global : (sols usPerm triPerm {0, 1, 2}).card = 4 := by
  rw [card_sols_eq usPerm triPerm (i := 0) (by decide)]
  decide

/-- The permutations of `S₅` that swap `x` and `y` under conjugation form the coset
`(1 2) V` of the Klein group `V = {1, x, y, x y}`. -/
theorem filter_swap_perm :
    univ.filter (fun a : Perm (Fin 5) => a * xPerm * a⁻¹ = yPerm ∧ a * yPerm * a⁻¹ = xPerm) =
      {swap 1 2, swap 1 2 * xPerm, swap 1 2 * yPerm, swap 1 2 * (xPerm * yPerm)} := by
  decide

/-- Every permutation swapping `x` and `y` under conjugation is odd. -/
theorem sign_of_swap_perm {a : Perm (Fin 5)} (h1 : a * xPerm * a⁻¹ = yPerm)
    (h2 : a * yPerm * a⁻¹ = xPerm) : Perm.sign a = -1 := by
  have ha : a ∈ univ.filter (fun a : Perm (Fin 5) =>
      a * xPerm * a⁻¹ = yPerm ∧ a * yPerm * a⁻¹ = xPerm) := by
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨h1, h2⟩
  rw [filter_swap_perm] at ha
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl <;>
    simp [xPerm, yPerm, Perm.sign_mul, Perm.sign_swap']

/-- Every global solution `(a, b)` of the triangle in `S₅` has `sign a = -1`. -/
theorem sign_of_mem_triPerm_global :
    ∀ p ∈ sols usPerm triPerm {0, 1, 2}, Perm.sign p.1 = -1 := by
  simp only [sols, mem_filter, mem_univ, true_and]
  rintro ⟨a, b⟩ hp
  have h0 : a * 1 * b = 1 := hp 0 (by decide)
  have h1 : a * xPerm * b = yPerm := hp 1 (by decide)
  have h2 : a * yPerm * b = xPerm := hp 2 (by decide)
  obtain rfl : b = a⁻¹ := eq_inv_of_mul_eq_one_right (by rwa [mul_one] at h0)
  exact sign_of_swap_perm h1 h2

end Symmetric

end WireTriangle
