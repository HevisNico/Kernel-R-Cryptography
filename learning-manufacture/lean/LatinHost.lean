import Mathlib
import Statement

/-! # Latin predicates: no flips, free projections, peeling counts (the A₅ host)

The A₅ host of `last-gate/TOPDOWN.md` reads each constraint as `P(x_{s 0}, …, x_{s (k−1)}) = b`
with `P` a *latin* operation: for every position `i` and every value of the other positions,
`x_i ↦ P x` is a bijection (`Latin`). The type case is `P(x, y, z) = xyz` in a group.

Main results
1. `latin_mul3`, `latin_mulList`, `latin_add3` : `xyz`, `x₀x₁⋯x_{k−1}` and `x + y + z` are latin
   over any group. `latin_A5` (`xyz` over `A₅`) and `latin_Z3` (`x + y + z` over `ℤ₃`, the abelian
   twin) are instances.
2. `eq_of_flip` : a latin constraint has no one-coordinate flip. If `x` and `x` with position `i`
   set to `a` give the same value, then `a = x i`. This is the opposite of
   `ForcingSwitch.threeForcing_flip`, where 3-forcing predicates always have such flips.
3. (L1) `exists_extend` : every partial assignment missing a position extends to a solution of
   `P x = b`, for every `b`. `latin_of_extend` : conversely, over a finite alphabet, full
   projections give a latin operation. `not_forcing` : no proper set of positions forces a value.
   `not_threeForcing` : a latin Boolean predicate on `k ≥ 4` inputs is not 3-forcing
   (`Statement.ThreeForcing`).
4. (L3, L4) Counting under peeling. A list of constraints *peels* (`Peels`) if its first
   constraint has a variable that no later constraint reads, and the rest peels.
   * `card_sol_cons` : putting such a constraint in front divides the number of solutions by `|A|`.
   * `card_sol_peel` : `|Sol| · |A|^c = |A|^|V|`, for every right-hand side.
   * `card_sol_tree` (L3) : if the scopes peel and there are exactly `1 + (k−1)c` variables
     (hypothesis `hV`; a latin hypertree with `c` constraints is the case in view), there are
     `|A|^{1+(k−2)c}` solutions. Measured on the tree's own variables, each new constraint
     brings `k − 1` fresh variables and one equation: a factor `|A|^{k−2}`.
   * `card_sol_uniform` (L4) : with the scopes fixed and peeling, every right-hand side has the
     same number of solutions. Hence (on paper) the planted right-hand side `b = P(x)`, `x`
     uniform, is uniform.

The abelian twin `ℤ₃` satisfies every statement here. None of them can therefore separate `A₅`
from `ℤ₃`, which Gaussian elimination solves (`last-gate/TOPDOWN.md`, obstruction M).
-/

set_option linter.unusedSectionVars false

namespace LatinHost

open Finset

variable {A : Type*} {k : ℕ}

/-- `P` is latin: for every position `i` and every value of the other positions, `x_i ↦ P x`
is a bijection. -/
def Latin (P : (Fin k → A) → A) : Prop :=
  ∀ (i : Fin k) (x : Fin k → A), Function.Bijective fun a => P (Function.update x i a)

section Basic

variable {P : (Fin k → A) → A}

/-- The constraint `P x = b` has exactly one completion at every position. -/
theorem existsUnique_completion (hP : Latin P) (i : Fin k) (x : Fin k → A) (b : A) :
    ∃! a, P (Function.update x i a) = b :=
  (hP i x).existsUnique b

/-- **No one-coordinate flip.** Changing one position of a latin constraint changes its value. -/
theorem eq_of_flip (hP : Latin P) {x : Fin k → A} {i : Fin k} {a : A}
    (h : P (Function.update x i a) = P x) : a = x i := by
  apply (hP i x).1
  show P (Function.update x i a) = P (Function.update x i (x i))
  rw [Function.update_eq_self]
  exact h

/-- **L1.** Every partial assignment missing position `i` extends to a solution of `P x = b`. -/
theorem exists_extend (hP : Latin P) {S : Finset (Fin k)} {i : Fin k} (hi : i ∉ S)
    (y : Fin k → A) (b : A) : ∃ x : Fin k → A, (∀ j ∈ S, x j = y j) ∧ P x = b := by
  obtain ⟨a, ha⟩ := (hP i y).2 b
  exact ⟨Function.update y i a,
    fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _, ha⟩

/-- Converse of L1 over a finite alphabet: if every assignment of all positions but `i` extends
to a solution of `P x = b`, for every `b`, then `P` is latin. -/
theorem latin_of_extend [Finite A] (h : ∀ (i : Fin k) (y : Fin k → A) (b : A),
    ∃ x : Fin k → A, (∀ j, j ≠ i → x j = y j) ∧ P x = b) : Latin P := by
  intro i y
  refine Finite.surjective_iff_bijective.1 fun b => ?_
  obtain ⟨x, hx, hb⟩ := h i y b
  refine ⟨x i, ?_⟩
  have hxy : Function.update y i (x i) = x := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · rw [Function.update_of_ne hj, hx j hj]
  simp only [hxy, hb]

/-- **No forcing set.** No set of positions missing `i` forces a value of a latin operation. -/
theorem not_forcing [Nontrivial A] (hP : Latin P) {S : Finset (Fin k)} {i : Fin k} (hi : i ∉ S)
    (z : Fin k → A) (b : A) : ¬ ∀ x : Fin k → A, (∀ j ∈ S, x j = z j) → P x = b := by
  intro h
  obtain ⟨b', hb'⟩ := exists_ne b
  obtain ⟨x, hx, hxb⟩ := exists_extend hP hi z b'
  exact hb' (hxb.symm.trans (h x hx))

/-- A latin Boolean predicate on `k ≥ 4` inputs is not 3-forcing. -/
theorem not_threeForcing {P : (Fin k → Bool) → Bool} (hP : Latin P) (hk : 4 ≤ k) :
    ¬ Statement.ThreeForcing P := by
  intro hF
  let i : Fin k := ⟨0, by omega⟩
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq (s := univ.erase i) (n := 3) (by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]; omega)
  obtain ⟨z, hz⟩ := hF S hcard true
  exact not_forcing hP (fun h => (mem_erase.1 (hS h)).1 rfl) z true hz

end Basic

/-! ## Groups -/

section Groups

variable (G : Type*) [Group G]

/-- `P(x, y, z) = xyz`. -/
def mul3 : (Fin 3 → G) → G := fun x => x 0 * x 1 * x 2

/-- `P(x₀, …, x_{k−1}) = x₀x₁⋯x_{k−1}`. -/
def mulList (k : ℕ) : (Fin k → G) → G := fun x => (List.ofFn x).prod

variable {G}

theorem ofFn_update (x : Fin k → G) (i : Fin k) (a : G) :
    List.ofFn (Function.update x i a) = (List.ofFn x).set i a := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_ofFn, List.getElem_set, Function.update_apply, Fin.ext_iff]
    by_cases h : n = i.1
    · simp [h]
    · simp [h, Ne.symm h]

variable (G)

/-- `x₀x₁⋯x_{k−1}` is latin over any group. -/
theorem latin_mulList : Latin (mulList G k) := by
  intro i x
  have key : ∀ a, mulList G k (Function.update x i a) =
      ((List.ofFn x).take i).prod * a * ((List.ofFn x).drop (i + 1)).prod := by
    intro a
    rw [mulList, ofFn_update, List.prod_set]
    simp
  simp only [key]
  refine ⟨fun a a' h => by simpa using h, fun b => ⟨((List.ofFn x).take i).prod⁻¹ * b *
    ((List.ofFn x).drop (i + 1)).prod⁻¹, by group⟩⟩

/-- `xyz` is latin over any group. -/
theorem latin_mul3 : Latin (mul3 G) := by
  have e : mul3 G = mulList G 3 := by
    funext x
    simp [mul3, mulList, List.ofFn_succ, mul_assoc]
  rw [e]
  exact latin_mulList G

/-- `xyz = b` over `A₅`: latin. -/
theorem latin_A5 : Latin (mul3 (alternatingGroup (Fin 5))) := latin_mul3 _

end Groups

section AddGroups

variable (G : Type*) [AddGroup G]

/-- `P(x, y, z) = x + y + z`. -/
def add3 : (Fin 3 → G) → G := fun x => x 0 + x 1 + x 2

/-- `x + y + z` is latin over any additive group. -/
theorem latin_add3 : Latin (add3 G) := latin_mul3 (Multiplicative G)

/-- `x + y + z = b` over `ℤ₃`, the abelian twin: latin too. -/
theorem latin_Z3 : Latin (add3 (ZMod 3)) := latin_add3 _

end AddGroups

/-! ## Counting solutions under peeling (L3, L4) -/

section Peel

variable {V : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
variable {P : (Fin k → A) → A}

/-- A constraint: a scope `s : Fin k → V` and a right-hand side `b`, read as `P (x ∘ s) = b`. -/
abbrev Cstr (V A : Type*) (k : ℕ) := (Fin k → V) × A

variable (P) in
/-- The solutions of a list of constraints. -/
def Sol (cs : List (Cstr V A k)) : Finset (V → A) :=
  univ.filter fun x => ∀ c ∈ cs, P (x ∘ c.1) = c.2

/-- A list of scopes *peels*: the first scope is injective and has a variable that no later
scope reads, and the rest peels. -/
def Peels : List (Fin k → V) → Prop
  | [] => True
  | s :: ss => Function.Injective s ∧ (∃ p, ∀ t ∈ ss, ∀ q, t q ≠ s p) ∧ Peels ss

theorem mem_sol {cs : List (Cstr V A k)} {x : V → A} :
    x ∈ Sol P cs ↔ ∀ c ∈ cs, P (x ∘ c.1) = c.2 := by
  simp [Sol]

/-- **One peeled constraint divides the count by `|A|`.** If constraint `(s, b)` has a variable
`s p` that no constraint of `cs` reads, then `|Sol cs| = |A| · |Sol ((s, b) :: cs)|`. -/
theorem card_sol_cons (hP : Latin P) {s : Fin k → V} (b : A) {cs : List (Cstr V A k)}
    (hs : Function.Injective s) {p : Fin k} (hp : ∀ c ∈ cs, ∀ q, c.1 q ≠ s p) :
    (Sol P cs).card = Fintype.card A * (Sol P ((s, b) :: cs)).card := by
  -- changing `x` at `s p` does not affect the other constraints
  have hother : ∀ (x : V → A) (a : A), ∀ c ∈ cs,
      Function.update x (s p) a ∘ c.1 = x ∘ c.1 := by
    intro x a c hc
    funext q
    exact Function.update_of_ne (hp c hc q) _ _
  have hview : ∀ (x : V → A) (a : A),
      Function.update x (s p) a ∘ s = Function.update (x ∘ s) p a :=
    fun x a => Function.update_comp_eq_of_injective x hs p a
  -- the value at `s p` that satisfies `(s, b)`
  have hex : ∀ x : V → A, ∃ a, P (Function.update (x ∘ s) p a) = b := fun x => (hP p (x ∘ s)).2 b
  choose g hg using hex
  have hinj : ∀ y : Fin k → A, Function.Injective fun a => P (Function.update y p a) :=
    fun y => (hP p y).1
  have hg_upd : ∀ (x : V → A) (a : A), g (Function.update x (s p) a) = g x := by
    intro x a
    apply hinj (Function.update x (s p) a ∘ s)
    show P (Function.update _ p (g _)) = P (Function.update _ p (g x))
    rw [hg, hview, Function.update_idem]
    exact (hg x).symm
  have hg_sol : ∀ x : V → A, P (x ∘ s) = b → g x = x (s p) := by
    intro x hx
    apply hinj (x ∘ s)
    show P (Function.update (x ∘ s) p (g x)) = P (Function.update (x ∘ s) p ((x ∘ s) p))
    rw [hg, Function.update_eq_self, hx]
  have hcard : (Sol P cs).card = (Sol P ((s, b) :: cs) ×ˢ (univ : Finset A)).card := by
    refine Finset.card_nbij' (fun x => (Function.update x (s p) (g x), x (s p)))
      (fun y => Function.update y.1 (s p) y.2) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [coe_product, coe_univ, Set.mem_prod, Set.mem_univ, and_true, mem_coe,
        mem_sol, List.forall_mem_cons] at hx ⊢
      refine ⟨?_, fun c hc => ?_⟩
      · rw [hview]
        exact hg x
      · rw [hother x (g x) c hc]
        exact hx c hc
    · rintro ⟨y, a⟩ hy
      simp only [coe_product, coe_univ, Set.mem_prod, Set.mem_univ, and_true, mem_coe,
        mem_sol, List.forall_mem_cons] at hy ⊢
      intro c hc
      rw [hother y a c hc]
      exact hy.2 c hc
    · intro x _
      simp [Function.update_idem]
    · rintro ⟨y, a⟩ hy
      simp only [coe_product, coe_univ, Set.mem_prod, Set.mem_univ, and_true, mem_coe,
        mem_sol, List.forall_mem_cons] at hy
      have hgy : g (Function.update y (s p) a) = y (s p) := by
        rw [hg_upd]
        exact hg_sol y hy.1
      simp only [hgy, Function.update_idem, Function.update_eq_self, Function.update_self]
  rw [hcard, card_product, card_univ, mul_comm]

/-- **Peeling count.** If the scopes peel, `|Sol| · |A|^c = |A|^|V|`, for every right-hand
side. -/
theorem card_sol_peel (hP : Latin P) (cs : List (Cstr V A k)) (hpeel : Peels (cs.map Prod.fst)) :
    (Sol P cs).card * Fintype.card A ^ cs.length = Fintype.card A ^ Fintype.card V := by
  induction cs with
  | nil => simp [Sol]
  | cons c cs ih =>
    obtain ⟨s, b⟩ := c
    simp only [List.map_cons, Peels] at hpeel
    obtain ⟨hs, ⟨p, hp⟩, hrest⟩ := hpeel
    have hp' : ∀ c ∈ cs, ∀ q, c.1 q ≠ s p := fun c hc q => hp c.1 (List.mem_map.2 ⟨c, hc, rfl⟩) q
    rw [← ih hrest, card_sol_cons hP b hs hp', List.length_cons, pow_succ]
    ring

/-- **L3.** If the `c` scopes peel and there are exactly `1 + (k−1)c` variables (`hV`), as for a
latin hypertree with `c` constraints, there are `|A|^{1+(k−2)c}` solutions, for every right-hand
side. -/
theorem card_sol_tree [Nonempty A] (hP : Latin P) (hk : 2 ≤ k) {cs : List (Cstr V A k)}
    (hpeel : Peels (cs.map Prod.fst)) (hV : Fintype.card V = 1 + (k - 1) * cs.length) :
    (Sol P cs).card = Fintype.card A ^ (1 + (k - 2) * cs.length) := by
  have h := card_sol_peel hP cs hpeel
  apply Nat.eq_of_mul_eq_mul_right (pow_pos (Fintype.card_pos (α := A)) cs.length)
  rw [h, hV, ← pow_add]
  congr 1
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have e1 : j + 2 - 1 = j + 1 := by omega
  have e2 : j + 2 - 2 = j := by omega
  rw [e1, e2]
  ring

/-- **L4.** With the scopes fixed and peeling, every right-hand side has the same number of
solutions: the planted right-hand side is uniform. -/
theorem card_sol_uniform [Nonempty A] (hP : Latin P) {cs cs' : List (Cstr V A k)}
    (hsc : cs.map Prod.fst = cs'.map Prod.fst) (hpeel : Peels (cs.map Prod.fst)) :
    (Sol P cs).card = (Sol P cs').card := by
  have h := card_sol_peel hP cs hpeel
  have h' := card_sol_peel hP cs' (hsc ▸ hpeel)
  have hlen : cs.length = cs'.length := by simpa using congrArg List.length hsc
  rw [← hlen, ← h] at h'
  exact (Nat.eq_of_mul_eq_mul_right (pow_pos (Fintype.card_pos (α := A)) _) h').symm

end Peel

end LatinHost
