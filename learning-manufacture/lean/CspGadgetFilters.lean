import CspGadget

/-! # Gadget curricula of balanced CSPs pass the filters (README §5, §8ter)

The separator dictionary of `ArrowPair.lean` lists cheap reasons why a curriculum has no exact
cover, each of which gives a small separator of the arrow-of-time pair:

* the **GF(q) row**: a weighting `a` with `a(L) = 0` on every lesson and `a(univ) ≠ 0`
  (`linear_separates`); over a field it exists iff the cover equations
  `∑_{L ∋ p} x L = 1` have no solution (`cover_eq_solvable_iff`);
* the **threshold row**: weights `y` with `y(⋃P) ≤ M` on every packing and `y(univ) > 2M`
  (`threshold_separates`).

Here we show that the gadget curricula `gadgetCurr K` of `CspGadget.lean` dodge both rows when the
CSP `K` is *balanced*, and that the rows pull back to the standard relaxations of `K`.

**Local assignments.** `fibLoc K j` is the set of satisfying assignments of constraint `j` that
are `false` outside `K.vars j`: one canonical representative per satisfying local assignment
on `K.vars j`. `K` is balanced (`BalancedCSP`) if every `fibLoc K j` is nonempty and, for every
`v ∈ K.vars j`, exactly half of `fibLoc K j` has `v = true`.

**The basic affine relaxation** (`IsRelaxSol`, `AffRelax`): unknowns `yV v b` and `yC j a`
(`a ∈ fibLoc K j`) with `∑_b yV v b = 1`, `∑_a yC j a = 1` and `∑_{a : a v = b} yC j a = yV v b`
for `v ∈ K.vars j`. With nonnegativity over an ordered field it is the basic LP (`BasicLP`).

Main results
1. `halfWeight_of_balanced` : for a balanced CSP and every weighting `y` of the ports (any
   linearly ordered field), some packing `P` of `gadgetCurr K` has `y(univ) ≤ 2·y(⋃P)`.
   Hence `noThresholdCert_of_balanced`: the hypotheses of `threshold_separates` never hold.
2. `coverSolvable_of_balanced`, `noLinearCert_of_balanced` : over a field with `2 ≠ 0` and
   `|fibLoc K j| ≠ 0`, the cover equations are solvable (`x(Var v b) = ½`,
   `x(Con j a) = 1/|fibLoc K j|`, collapsed lessons added up), so there is no GF(q) certificate.
   `coverSolvable_of_commonPoint` : the criterion for characteristic 2 (any commutative ring),
   from a point `t` and affine combinations of each fibre with marginals `t`.
3. `gold_balanced`, `gold_coverSolvable`, `gold_passesFilters` : Goldreich's `xorAnd` CSP
   `goldK S y` is balanced (16 local solutions per constraint, all marginals 8) and its gadget
   curriculum passes the threshold row over every ordered field and the GF(q) row over every
   field, for every wiring `S` and every `y` (characteristic 2: `t = 0`, with the fibre points
   `00000` for `y_j = 0` and `10010, 10001, 00011` for `y_j = 1`). `gadget_filters_depth_linear`:
   for all but a `128K⁴/n` fraction of the wirings and every `y`, the gadget curriculum passes
   every filter **and** every separating decision tree has depth `> ⌊n/M⌋`.
4. `coverSolvable_iff_affRelax` (any commutative ring) and `fracCover_iff_basicLP` (any ordered
   field) : the GF(q) row pulls back to the affine relaxation, fractional exact covers to the
   basic LP. `xOf_varL`, `xOf_conL` give the explicit values of the solutions.

The bridge in both directions is `xOf`: weights on the *descriptions* `Var v b` and
`Con j a` (`a ∈ fibLoc K j`) pushed forward to the lessons; descriptions that give the same lesson
(`Var v true = Var v false = {X v}` when `v` is in no constraint, `Con j a = {C j}` when
`K.vars j = ∅`) add up, and `sum_xOf` turns the cover equations into the port coverage `cov`.
-/

set_option linter.unusedSectionVars false

namespace CspGadgetFilters

universe u

open scoped List
open Finset M2 HardHalf CspGadget

/-! ## The filters, for any curriculum -/

section Filters

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The cover equations `∑_{L ∈ c, p ∈ L} x L = 1` (one per port) have a solution over `R`. -/
def CoverSolvable (R : Type*) [CommRing R] (c : List (Finset α)) : Prop :=
  ∃ x : Finset α → R, ∀ p, ∑ L ∈ c.toFinset with p ∈ L, x L = 1

/-- A fractional exact cover over the ordered field `F`: a nonnegative solution of the cover
equations. -/
def FracCover (F : Type*) [Field F] [LinearOrder F] (c : List (Finset α)) : Prop :=
  ∃ x : Finset α → F, (∀ L ∈ c, 0 ≤ x L) ∧ ∀ p, ∑ L ∈ c.toFinset with p ∈ L, x L = 1

/-- The curriculum passes the GF(q) row over `R`: no weighting is zero on every lesson and
nonzero in total. -/
def NoLinearCert (R : Type*) [CommRing R] (c : List (Finset α)) : Prop :=
  ¬ ∃ a : α → R, (∀ L ∈ c, ∑ p ∈ L, a p = 0) ∧ ∑ p, a p ≠ 0

/-- The half-weight packing property over the ordered field `F`: for every weighting `y`, some
packing carries at least half of the total weight. -/
def HalfWeight (F : Type*) [Field F] [LinearOrder F] (c : List (Finset α)) : Prop :=
  ∀ y : α → F, ∃ P, P <+~ c ∧ P.Pairwise Disjoint ∧ ∑ p, y p ≤ 2 * ∑ p ∈ bigU P, y p

/-- The curriculum passes the threshold row over `F`: the hypotheses of `threshold_separates`
(a bound `M` on every packing union, total weight above `2M`) never hold. -/
def NoThresholdCert (F : Type*) [Field F] [LinearOrder F] (c : List (Finset α)) : Prop :=
  ¬ ∃ (y : α → F) (M : F), (∀ P, P <+~ c → P.Pairwise Disjoint → ∑ p ∈ bigU P, y p ≤ M) ∧
    2 * M < ∑ p, y p

/-- Solvable cover equations rule out a GF(q) certificate (`sum_eq_zero_of_cover_eq`). -/
theorem noLinearCert_of_coverSolvable {R : Type*} [CommRing R] {c : List (Finset α)}
    (h : CoverSolvable R c) : NoLinearCert R c := by
  rintro ⟨a, ha, htot⟩
  obtain ⟨x, hx⟩ := h
  exact htot (sum_eq_zero_of_cover_eq ha hx)

/-- Over a field the GF(q) row is exactly solvability of the cover equations
(`cover_eq_solvable_iff`). -/
theorem noLinearCert_iff_coverSolvable {F : Type*} [Field F] {c : List (Finset α)} :
    NoLinearCert F c ↔ CoverSolvable F c :=
  cover_eq_solvable_iff.symm

/-- The half-weight property rules out a threshold certificate. -/
theorem noThresholdCert_of_halfWeight {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {c : List (Finset α)} (h : HalfWeight F c) : NoThresholdCert F c := by
  rintro ⟨y, M, hM, htot⟩
  obtain ⟨P, hP, hdP, hy⟩ := h y
  have := hM P hP hdP
  linarith

/-- The weight of the union of a pairwise disjoint family of lessons, listed. -/
theorem sum_bigU_toList {R : Type*} [AddCommMonoid R] (y : α → R) {F : Finset (Finset α)}
    (hd : F.toList.Pairwise Disjoint) : ∑ p ∈ bigU F.toList, y p = ∑ L ∈ F, ∑ p ∈ L, y p := by
  rw [sum_bigU y hd, Finset.sum_map_toList]

end Filters

/-! ## Local assignments, balance, the relaxation, and the push-forward -/

section Gadget

variable {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V] [DecidableEq ι]
variable (K : CSP V ι)

/-- The satisfying local assignments of constraint `j`, each represented by its extension by
`false` outside `K.vars j`. -/
def fibLoc (j : ι) : Finset (V → Bool) :=
  univ.filter fun a => K.con j a = true ∧ ∀ v, v ∉ K.vars j → a v = false

/-- **Balanced CSP**: every constraint is satisfiable and, for each of its variables `v`, exactly
half of its satisfying local assignments have `v = true`. -/
def BalancedCSP : Prop :=
  ∀ j, (fibLoc K j).Nonempty ∧
    ∀ v ∈ K.vars j, 2 * ((fibLoc K j).filter fun a => a v = true).card = (fibLoc K j).card

/-- A solution of the **basic affine relaxation** of `K`: `yV v b` and `yC j a`
(`a ∈ fibLoc K j`) with `∑_b yV v b = 1`, `∑_a yC j a = 1` and, for `v ∈ K.vars j`,
`∑_{a : a v = b} yC j a = yV v b`. -/
def IsRelaxSol {R : Type*} [CommRing R] (yV : V → Bool → R) (yC : ι → (V → Bool) → R) : Prop :=
  (∀ v, yV v true + yV v false = 1) ∧ (∀ j, ∑ a ∈ fibLoc K j, yC j a = 1) ∧
    ∀ j, ∀ v ∈ K.vars j, ∀ b, ∑ a ∈ fibLoc K j with a v = b, yC j a = yV v b

/-- The basic affine relaxation of `K` is solvable over `R`. -/
def AffRelax (R : Type*) [CommRing R] : Prop :=
  ∃ (yV : V → Bool → R) (yC : ι → (V → Bool) → R), IsRelaxSol K yV yC

/-- The basic LP relaxation of `K` is feasible over the ordered field `F`. -/
def BasicLP (F : Type*) [Field F] [LinearOrder F] : Prop :=
  ∃ (yV : V → Bool → F) (yC : ι → (V → Bool) → F), IsRelaxSol K yV yC ∧
    (∀ v b, 0 ≤ yV v b) ∧ ∀ j, ∀ a ∈ fibLoc K j, 0 ≤ yC j a

variable {R : Type*} [CommRing R]

/-- The coverage of port `p` by weights on the descriptions `Var v b` and `Con j a`
(`a ∈ fibLoc K j`). -/
def cov (wV : V → Bool → R) (wC : ι → (V → Bool) → R) (p : Port K) : R :=
  (∑ v, ∑ b, if p ∈ varL K v b then wV v b else 0) +
    ∑ j, ∑ a ∈ fibLoc K j, if p ∈ conL K j a then wC j a else 0

/-- The push-forward of description weights to lessons: a lesson gets the total weight of the
descriptions that give it. -/
def xOf (wV : V → Bool → R) (wC : ι → (V → Bool) → R) (L : Finset (Port K)) : R :=
  (∑ v, ∑ b, if varL K v b = L then wV v b else 0) +
    ∑ j, ∑ a ∈ fibLoc K j, if conL K j a = L then wC j a else 0

variable {K}

theorem con_of_mem_fibLoc {j : ι} {a : V → Bool} (h : a ∈ fibLoc K j) : K.con j a = true :=
  (mem_filter.1 h).2.1

theorem varL_mem_lessons (v : V) (b : Bool) : varL K v b ∈ lessons K :=
  mem_lessons.2 (Or.inl ⟨v, b, rfl⟩)

theorem conL_mem_lessons {j : ι} {a : V → Bool} (h : K.con j a = true) :
    conL K j a ∈ lessons K :=
  mem_lessons.2 (Or.inr ⟨j, a, h, rfl⟩)

theorem gadgetCurr_toFinset : (gadgetCurr K).toFinset = lessons K := toList_toFinset _

/-- **Push-forward.** The cover equation of port `p` for `xOf wV wC` is its coverage. -/
theorem sum_xOf (wV : V → Bool → R) (wC : ι → (V → Bool) → R) (p : Port K) :
    ∑ L ∈ (gadgetCurr K).toFinset with p ∈ L, xOf K wV wC L = cov K wV wC p := by
  rw [gadgetCurr_toFinset]
  simp only [xOf, cov, sum_add_distrib]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_ite_eq]
    simp [mem_filter, varL_mem_lessons]
  · rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun a ha => ?_
    rw [sum_ite_eq]
    simp [mem_filter, conL_mem_lessons (con_of_mem_fibLoc ha)]

/-- **Double counting.** Weighting the coverage by `y` gives the weights of the descriptions. -/
theorem sum_mul_cov (y : Port K → R) (wV : V → Bool → R) (wC : ι → (V → Bool) → R) :
    ∑ p, y p * cov K wV wC p =
      (∑ v, ∑ b, wV v b * ∑ p ∈ varL K v b, y p) +
        ∑ j, ∑ a ∈ fibLoc K j, wC j a * ∑ p ∈ conL K j a, y p := by
  simp only [cov, mul_add, sum_add_distrib, mul_sum]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    simp [mul_ite, sum_ite_mem, mul_comm]
  · rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    simp [mul_ite, sum_ite_mem, mul_comm]

theorem cov_X (wV : V → Bool → R) (wC : ι → (V → Bool) → R) (u : V) :
    cov K wV wC (X K u) = wV u true + wV u false := by
  simp [cov]

theorem cov_C (wV : V → Bool → R) (wC : ι → (V → Bool) → R) (i : ι) :
    cov K wV wC (Cp K i) = ∑ a ∈ fibLoc K i, wC i a := by
  simp [cov, sum_ite_irrel]

theorem cov_Q (wV : V → Bool → R) (wC : ι → (V → Bool) → R) (i : ι) (x : K.vars i) (c : Bool) :
    cov K wV wC (Q K i x c) = wV x.1 c + ∑ a ∈ fibLoc K i with a x.1 = !c, wC i a := by
  simp only [cov, inq_mem_varL, inq_mem_conL, ite_and, sum_ite_irrel, sum_const_zero,
    sum_ite_eq, mem_univ, ite_true, sum_filter]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  cases c <;> cases a x.1 <;> rfl

/-- A solution of the relaxation covers every port exactly once. -/
theorem cov_eq_one {yV : V → Bool → R} {yC : ι → (V → Bool) → R} (h : IsRelaxSol K yV yC)
    (p : Port K) : cov K yV yC p = 1 := by
  rcases p with u | i | ⟨i, x, c⟩
  · exact (cov_X yV yC u).trans (h.1 u)
  · exact (cov_C yV yC i).trans (h.2.1 i)
  · refine (cov_Q yV yC i x c).trans ?_
    rw [h.2.2 i x.1 x.2 (!c)]
    cases c
    · rw [Bool.not_false, add_comm]; exact h.1 x.1
    · rw [Bool.not_true]; exact h.1 x.1

/-- **Relaxation ⇒ cover equations** (any commutative ring): `xOf yV yC` solves them. -/
theorem coverSolvable_of_isRelaxSol {yV : V → Bool → R} {yC : ι → (V → Bool) → R}
    (h : IsRelaxSol K yV yC) : CoverSolvable R (gadgetCurr K) :=
  ⟨xOf K yV yC, fun p => (sum_xOf yV yC p).trans (cov_eq_one h p)⟩

theorem coverSolvable_of_affRelax (h : AffRelax K R) : CoverSolvable R (gadgetCurr K) := by
  obtain ⟨yV, yC, h⟩ := h
  exact coverSolvable_of_isRelaxSol h

/-! ## The GF(q) row (main result 2) -/

/-- In a balanced CSP both values of `v ∈ K.vars j` take exactly half of `fibLoc K j`. -/
theorem balanced_count (hK : BalancedCSP K) {j : ι} {v : V} (hv : v ∈ K.vars j) (b : Bool) :
    2 * ((fibLoc K j).filter fun a => a v = b).card = (fibLoc K j).card := by
  have h1 := (hK j).2 v hv
  cases b
  · have h2 := card_filter_add_card_filter_not (s := fibLoc K j) (fun a => a v = true)
    simp only [Bool.not_eq_true] at h2
    omega
  · exact h1

/-- **The uniform solution.** Over a field with `2 ≠ 0` and every `|fibLoc K j| ≠ 0`,
`yV = ½`, `yC j a = 1/|fibLoc K j|` solves the relaxation of a balanced CSP. -/
theorem isRelaxSol_uniform {F : Type*} [Field F] (hK : BalancedCSP K) (h2 : (2 : F) ≠ 0)
    (hfib : ∀ j, ((fibLoc K j).card : F) ≠ 0) :
    IsRelaxSol K (fun _ _ => (2 : F)⁻¹) (fun j _ => ((fibLoc K j).card : F)⁻¹) := by
  refine ⟨fun v => ?_, fun j => ?_, fun j v hv b => ?_⟩
  · rw [← two_mul, mul_inv_cancel₀ h2]
  · rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ (hfib j)]
  · rw [sum_const, nsmul_eq_mul]
    have hc : (2 : F) * ((fibLoc K j).filter fun a => a v = b).card = (fibLoc K j).card := by
      have := congrArg (Nat.cast (R := F)) (balanced_count hK hv b)
      push_cast at this
      exact this
    have hne : (((fibLoc K j).filter fun a => a v = b).card : F) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hc
      exact hfib j hc.symm
    rw [← hc, mul_inv, mul_left_comm, mul_inv_cancel₀ hne, mul_one]

/-- **GF(q) row, balanced CSPs.** Over a field with `2 ≠ 0` in which no `|fibLoc K j|` vanishes
(e.g. `ℚ`, or `GF(q)` for odd `q` when every `|fibLoc K j|` is a power of 2), the cover
equations of the gadget curriculum of a balanced CSP are solvable: `x(Var v b) = ½`,
`x(Con j a) = 1/|fibLoc K j|`, summed over coinciding descriptions (so `x({X v}) = 1` for a
variable in no constraint). -/
theorem coverSolvable_of_balanced {F : Type*} [Field F] (hK : BalancedCSP K) (h2 : (2 : F) ≠ 0)
    (hfib : ∀ j, ((fibLoc K j).card : F) ≠ 0) : CoverSolvable F (gadgetCurr K) :=
  coverSolvable_of_isRelaxSol (isRelaxSol_uniform hK h2 hfib)

/-- Hence no GF(q) certificate. -/
theorem noLinearCert_of_balanced {F : Type*} [Field F] (hK : BalancedCSP K) (h2 : (2 : F) ≠ 0)
    (hfib : ∀ j, ((fibLoc K j).card : F) ≠ 0) : NoLinearCert F (gadgetCurr K) :=
  noLinearCert_of_coverSolvable (coverSolvable_of_balanced hK h2 hfib)

/-- **Common-point criterion** (any commutative ring, made for characteristic 2). Let `t : V → R`
and, for each constraint `j`, coefficients `c j` on `fibLoc K j` with `∑_a c j a = 1` and
`∑_{a : a v = true} c j a = t v` for every `v ∈ K.vars j` (the fibres' affine hulls share the point
`t`). Then the cover equations are solvable, with `x(Var v true) = t v`,
`x(Var v false) = 1 - t v` and `x(Con j a) = c j a` (coinciding descriptions added up). The
convention `Con j a ∋ q j v (!a v)` makes the condition at `q j v b` read
`x(Var v b) + ∑_{a v = !b} c j a = 1`, which is the marginal condition above. -/
theorem coverSolvable_of_commonPoint (t : V → R) (c : ι → (V → Bool) → R)
    (hc1 : ∀ j, ∑ a ∈ fibLoc K j, c j a = 1)
    (hct : ∀ j, ∀ v ∈ K.vars j, ∑ a ∈ fibLoc K j with a v = true, c j a = t v) :
    CoverSolvable R (gadgetCurr K) := by
  refine coverSolvable_of_isRelaxSol (yV := fun v b => if b then t v else 1 - t v) (yC := c)
    ⟨fun v => by simp, hc1, fun j v hv b => ?_⟩
  cases b
  · have h := sum_filter_add_sum_filter_not (fibLoc K j) (fun a => a v = true) (c j)
    simp only [Bool.not_eq_true] at h
    rw [hc1 j, hct j v hv] at h
    simp only [Bool.false_eq_true, ite_false]
    rw [← h]
    ring
  · simpa using hct j v hv

/-! ## The threshold row: half-weight (main result 1) -/

theorem varL_injective_of_eq {v u : V} {b b' : Bool} (h : varL K v b = varL K u b') : v = u := by
  have : X K v ∈ varL K u b' := h ▸ (inl_mem_varL.2 rfl)
  exact inl_mem_varL.1 this

theorem conL_injective_of_eq {j i : ι} {a a' : V → Bool} (h : conL K j a = conL K i a') :
    j = i := by
  have : Cp K j ∈ conL K i a' := h ▸ (inC_mem_conL.2 rfl)
  exact inC_mem_conL.1 this

/-- **Half-weight packing property for balanced CSPs.** For every weighting `y` of the ports
(over any linearly ordered field), some packing `P` of the gadget curriculum carries at least
half of the total weight: `y(univ) ≤ 2·y(⋃P)`.

Two packings: `A = {Var v (z v)}` with `z v` the heavier of the two values, and
`B = {Con j (a j)}` with `a j ∈ fibLoc K j` of largest weight. By double counting
(`sum_mul_cov` with the uniform relaxation solution, which covers every port exactly once),
`y(univ) = ∑_v avg_b y(Var v b) + ∑_j avg_a y(Con j a) ≤ y(⋃A) + y(⋃B)`, so one of the two
carries half. -/
theorem halfWeight_of_balanced {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (hK : BalancedCSP K) : HalfWeight F (gadgetCurr K) := by
  intro y
  set Y : Finset (Port K) → F := fun L => ∑ p ∈ L, y p with hYdef
  have hNpos : ∀ j, (0 : F) < (fibLoc K j).card := fun j => Nat.cast_pos.2 (hK j).1.card_pos
  have hrel := isRelaxSol_uniform hK (two_ne_zero (α := F)) fun j => (hNpos j).ne'
  have htot : ∑ p, y p = (∑ v, ∑ b, (2 : F)⁻¹ * Y (varL K v b)) +
      ∑ j, ∑ a ∈ fibLoc K j, ((fibLoc K j).card : F)⁻¹ * Y (conL K j a) := by
    rw [← sum_mul_cov]
    simp [cov_eq_one hrel]
  -- the packing `A`
  let z : V → Bool := fun v => decide (Y (varL K v false) ≤ Y (varL K v true))
  have hz : ∀ v, ∑ b, (2 : F)⁻¹ * Y (varL K v b) ≤ Y (varL K v (z v)) := by
    intro v
    rw [Fintype.sum_bool]
    by_cases h : Y (varL K v false) ≤ Y (varL K v true)
    · have : z v = true := decide_eq_true h
      rw [this]
      linarith
    · have : z v = false := decide_eq_false h
      rw [this]
      linarith
  -- the packing `B`
  have hex : ∀ j, ∃ a ∈ fibLoc K j, ∀ a' ∈ fibLoc K j, Y (conL K j a') ≤ Y (conL K j a) :=
    fun j => exists_max_image _ _ (hK j).1
  choose aj haj hmax using hex
  have hC : ∀ j, ∑ a ∈ fibLoc K j, ((fibLoc K j).card : F)⁻¹ * Y (conL K j a) ≤
      Y (conL K j (aj j)) := by
    intro j
    calc ∑ a ∈ fibLoc K j, ((fibLoc K j).card : F)⁻¹ * Y (conL K j a)
        ≤ ∑ _a ∈ fibLoc K j, ((fibLoc K j).card : F)⁻¹ * Y (conL K j (aj j)) :=
          sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hmax j a ha)
            (inv_nonneg.2 (hNpos j).le)
      _ = Y (conL K j (aj j)) := by
          rw [sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (hNpos j).ne', one_mul]
  -- both are packings
  set FA : Finset (Finset (Port K)) := univ.image fun v => varL K v (z v) with hFA
  set FB : Finset (Finset (Port K)) := univ.image fun j => conL K j (aj j) with hFB
  obtain ⟨hA1, hA2⟩ := packing_of_finset (F := FA)
    (fun L hL => by
      obtain ⟨v, -, rfl⟩ := mem_image.1 hL
      exact varL_mem_lessons v (z v))
    (fun L₁ h₁ L₂ h₂ hne => by
      obtain ⟨v, -, rfl⟩ := mem_image.1 h₁
      obtain ⟨u, -, rfl⟩ := mem_image.1 h₂
      exact disjoint_varL_varL (fun e => hne (by rw [e])) _ _)
  obtain ⟨hB1, hB2⟩ := packing_of_finset (F := FB)
    (fun L hL => by
      obtain ⟨j, -, rfl⟩ := mem_image.1 hL
      exact conL_mem_lessons (con_of_mem_fibLoc (haj j)))
    (fun L₁ h₁ L₂ h₂ hne => by
      obtain ⟨j, -, rfl⟩ := mem_image.1 h₁
      obtain ⟨i, -, rfl⟩ := mem_image.1 h₂
      exact disjoint_conL_conL (fun e => hne (by rw [e])) _ _)
  have wA : ∑ p ∈ bigU FA.toList, y p = ∑ v, Y (varL K v (z v)) := by
    rw [sum_bigU_toList y hA2, hFA, sum_image fun v _ u _ e => varL_injective_of_eq e]
  have wB : ∑ p ∈ bigU FB.toList, y p = ∑ j, Y (conL K j (aj j)) := by
    rw [sum_bigU_toList y hB2, hFB, sum_image fun j _ i _ e => conL_injective_of_eq e]
  have hle : ∑ p, y p ≤ ∑ v, Y (varL K v (z v)) + ∑ j, Y (conL K j (aj j)) := by
    rw [htot]
    exact add_le_add (sum_le_sum fun v _ => hz v) (sum_le_sum fun j _ => hC j)
  rcases le_total (∑ v, Y (varL K v (z v))) (∑ j, Y (conL K j (aj j))) with h | h
  · exact ⟨FB.toList, hB1, hB2, by rw [wB]; linarith⟩
  · exact ⟨FA.toList, hA1, hA2, by rw [wA]; linarith⟩

/-- **Threshold row, balanced CSPs.** No weighting of the ports and bound `M` satisfy the
hypotheses of `threshold_separates` for the gadget curriculum of a balanced CSP. -/
theorem noThresholdCert_of_balanced {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (hK : BalancedCSP K) : NoThresholdCert F (gadgetCurr K) :=
  noThresholdCert_of_halfWeight (halfWeight_of_balanced hK)

/-! ## Pull-back (main result 4): cover equations = affine relaxation, fractional covers = LP -/

variable (K) in
/-- The canonical representative of the local assignment `a` restricted to `K.vars j`. -/
def canon (j : ι) (a : V → Bool) : V → Bool := fun v => if v ∈ K.vars j then a v else false

theorem con_canon (j : ι) (a : V → Bool) : K.con j (canon K j a) = K.con j a :=
  K.local_ j _ _ fun v hv => by simp [canon, hv]

theorem canon_mem_fibLoc {j : ι} {a : V → Bool} (h : K.con j a = true) :
    canon K j a ∈ fibLoc K j := by
  simp only [fibLoc, mem_filter, mem_univ, true_and]
  exact ⟨(con_canon j a).trans h, fun v hv => by simp [canon, hv]⟩

theorem conL_canon (j : ι) (a : V → Bool) : conL K j (canon K j a) = conL K j a := by
  ext p
  rcases p with u | i | ⟨i, x, c⟩
  · simp
  · simp
  · simp only [inq_mem_conL]
    constructor <;> rintro ⟨rfl, h⟩ <;> refine ⟨rfl, ?_⟩ <;> simpa [canon, x.2] using h

/-- Distinct local assignments give distinct lessons `Con j a`. -/
theorem conL_injOn (j : ι) : Set.InjOn (conL K j) (fibLoc K j) := by
  intro a ha a' ha' h
  have ha1 := mem_filter.1 ha
  have ha2 := mem_filter.1 ha'
  funext v
  by_cases hv : v ∈ K.vars j
  · have h1 : Q K j ⟨v, hv⟩ (!a v) ∈ conL K j a' := by
      rw [← h]; simp
    simp only [inq_mem_conL, true_and] at h1
    cases h2 : a v <;> cases h3 : a' v <;> simp_all
  · rw [ha1.2.2 v hv, ha2.2.2 v hv]

/-- **The values of the push-forward on `Var v b`**: `wV v b`, or `wV v true + wV v false` when
the two lessons coincide (`v` in no constraint; e.g. `x({X v}) = ½ + ½ = 1` for the uniform
solution). -/
theorem xOf_varL (wV : V → Bool → R) (wC : ι → (V → Bool) → R) (v : V) (b : Bool) :
    xOf K wV wC (varL K v b) =
      if varL K v true = varL K v false then wV v true + wV v false else wV v b := by
  have hC : (∑ j, ∑ a ∈ fibLoc K j, if conL K j a = varL K v b then wC j a else 0) = 0 :=
    sum_eq_zero fun j _ => sum_eq_zero fun a _ => ite_eq_right fun h => varL_ne_conL v b j a h.symm
  rw [xOf, hC, add_zero, sum_eq_single v (fun u _ hu => sum_eq_zero fun b' _ =>
      ite_eq_right fun h => hu (varL_injective_of_eq h)) (fun h => absurd (mem_univ v) h),
    Fintype.sum_bool]
  by_cases h : varL K v true = varL K v false
  · cases b <;> simp [h]
  · cases b <;> simp [h, Ne.symm h]

/-- **The values of the push-forward on `Con j a`**: `wC j a`, for `a ∈ fibLoc K j` (distinct
local assignments give distinct lessons, `conL_injOn`). -/
theorem xOf_conL (wV : V → Bool → R) (wC : ι → (V → Bool) → R) {j : ι} {a : V → Bool}
    (ha : a ∈ fibLoc K j) : xOf K wV wC (conL K j a) = wC j a := by
  have hV : (∑ v, ∑ b, if varL K v b = conL K j a then wV v b else 0) = 0 :=
    sum_eq_zero fun v _ => sum_eq_zero fun b _ => ite_eq_right (varL_ne_conL v b j a)
  rw [xOf, hV, zero_add, sum_eq_single j (fun i _ hi => sum_eq_zero fun a' _ =>
      ite_eq_right fun h => hi (conL_injective_of_eq h)) (fun h => absurd (mem_univ j) h),
    sum_eq_single a (fun a' ha' hne => ite_eq_right fun h => hne (conL_injOn j ha' ha h))
      (fun h => absurd ha h), ite_eq_left rfl]

/-- A variable of some constraint has two distinct lessons `Var v true ≠ Var v false`. -/
theorem varL_ne_of_mem {j : ι} {v : V} (hv : v ∈ K.vars j) : varL K v true ≠ varL K v false := by
  intro h
  have h1 : Q K j ⟨v, hv⟩ true ∈ varL K v false := by
    rw [← h]; simp
  simp at h1

/-- The lessons through `X v`: `Var v true` and `Var v false` (one lesson if they coincide). -/
theorem lessons_filter_X (v : V) :
    (lessons K).filter (fun L => X K v ∈ L) = {varL K v true, varL K v false} := by
  ext L
  simp only [mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hL, hv⟩
    rcases mem_lessons.1 hL with ⟨u, b, rfl⟩ | ⟨j, a, -, rfl⟩
    · rw [inl_mem_varL] at hv
      subst hv
      cases b <;> simp
    · simp at hv
  · rintro (rfl | rfl) <;> exact ⟨varL_mem_lessons _ _, by simp⟩

/-- The lessons through `C j`: the `Con j a`, one per local assignment. -/
theorem lessons_filter_C (j : ι) :
    (lessons K).filter (fun L => Cp K j ∈ L) = (fibLoc K j).image (conL K j) := by
  ext L
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨hL, hj⟩
    rcases mem_lessons.1 hL with ⟨u, b, rfl⟩ | ⟨i, a, ha, rfl⟩
    · simp at hj
    · obtain rfl := inC_mem_conL.1 hj
      exact ⟨canon K _ a, canon_mem_fibLoc ha, conL_canon _ a⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨conL_mem_lessons (con_of_mem_fibLoc ha), by simp⟩

/-- The lessons through `q j v c`: `Var v c`, and the `Con j a` with `a v = !c`. -/
theorem lessons_filter_Q (j : ι) (x : K.vars j) (c : Bool) :
    (lessons K).filter (fun L => Q K j x c ∈ L) =
      insert (varL K x.1 c) (((fibLoc K j).filter fun a => a x.1 = !c).image (conL K j)) := by
  ext L
  simp only [mem_filter, mem_insert, mem_image]
  constructor
  · rintro ⟨hL, hq⟩
    rcases mem_lessons.1 hL with ⟨u, b, rfl⟩ | ⟨i, a, ha, rfl⟩
    · rw [inq_mem_varL] at hq
      obtain ⟨rfl, rfl⟩ := hq
      exact Or.inl rfl
    · rw [inq_mem_conL] at hq
      obtain ⟨rfl, hc⟩ := hq
      refine Or.inr ⟨canon K _ a, ⟨canon_mem_fibLoc ha, ?_⟩, conL_canon _ a⟩
      simp [canon, x.2, hc]
  · rintro (rfl | ⟨a, ⟨ha, hax⟩, rfl⟩)
    · exact ⟨varL_mem_lessons _ _, by simp⟩
    · exact ⟨conL_mem_lessons (con_of_mem_fibLoc ha), by simp [hax]⟩

theorem varL_not_mem_image (v : V) (b : Bool) (j : ι) (s : Finset (V → Bool)) :
    varL K v b ∉ s.image (conL K j) := by
  simp only [mem_image, not_exists, not_and]
  exact fun a _ h => varL_ne_conL v b j a h.symm

/-- **Cover equations ⇒ relaxation** (any commutative ring): `yV v true = x(Var v true)`,
`yV v false = 1 - x(Var v true)`, `yC j a = x(Con j a)`. -/
theorem isRelaxSol_of_cover {x : Finset (Port K) → R}
    (hx : ∀ p, ∑ L ∈ (gadgetCurr K).toFinset with p ∈ L, x L = 1) :
    IsRelaxSol K (fun v b => if b then x (varL K v true) else 1 - x (varL K v true))
      (fun j a => x (conL K j a)) := by
  simp only [gadgetCurr_toFinset] at hx
  refine ⟨fun v => by simp, fun j => ?_, fun j v hv b => ?_⟩
  · have h := hx (Cp K j)
    rwa [lessons_filter_C, sum_image (conL_injOn j)] at h
  · have h := hx (Q K j ⟨v, hv⟩ (!b))
    rw [lessons_filter_Q, sum_insert (varL_not_mem_image _ _ _ _),
      sum_image fun a ha a' ha' e => conL_injOn j (mem_filter.1 ha).1 (mem_filter.1 ha').1 e]
      at h
    simp only [Bool.not_not] at h
    cases b
    · simp only [Bool.false_eq_true, ite_false, Bool.not_false] at h ⊢
      rw [← h]
      ring
    · have hX := hx (X K v)
      rw [lessons_filter_X, sum_pair (varL_ne_of_mem hv)] at hX
      simp only [ite_true, Bool.not_true] at h ⊢
      linear_combination h - hX

variable (K R) in
/-- **Pull-back of the GF(q) row** (any commutative ring `R`): the cover equations of the gadget
curriculum are solvable over `R` iff the basic affine relaxation of `K` is. -/
theorem coverSolvable_iff_affRelax : CoverSolvable R (gadgetCurr K) ↔ AffRelax K R :=
  ⟨fun ⟨_, hx⟩ => ⟨_, _, isRelaxSol_of_cover hx⟩, coverSolvable_of_affRelax⟩

variable (K) in
/-- **Pull-back of fractional exact covers** (any linearly ordered field `F`): the gadget
curriculum has a fractional exact cover iff the basic LP relaxation of `K` is feasible. -/
theorem fracCover_iff_basicLP (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    FracCover F (gadgetCurr K) ↔ BasicLP K F := by
  constructor
  · rintro ⟨x, hx0, hx⟩
    refine ⟨_, _, isRelaxSol_of_cover hx, fun v b => ?_, fun j a ha => ?_⟩
    · have h0 : 0 ≤ x (varL K v true) := hx0 _ (mem_toList.2 (varL_mem_lessons v true))
      cases b
      · have h1 : x (varL K v true) ≤ 1 := by
          have h := hx (X K v)
          rw [gadgetCurr_toFinset] at h
          rw [← h]
          refine single_le_sum (fun L hL => hx0 L (mem_toList.2 (mem_filter.1 hL).1)) ?_
          exact mem_filter.2 ⟨varL_mem_lessons v true, by simp⟩
        simp only [Bool.false_eq_true, ite_false]
        linarith
      · simpa using h0
    · exact hx0 _ (mem_toList.2 (conL_mem_lessons (con_of_mem_fibLoc ha)))
  · rintro ⟨yV, yC, h, hV, hC⟩
    refine ⟨xOf K yV yC, fun L _ => ?_, fun p => (sum_xOf yV yC p).trans (cov_eq_one h p)⟩
    refine add_nonneg (sum_nonneg fun v _ => sum_nonneg fun b _ => ?_)
      (sum_nonneg fun j _ => sum_nonneg fun a ha => ?_)
    · split_ifs
      · exact hV v b
      · exact le_rfl
    · split_ifs
      · exact hC j a ha
      · exact le_rfl

end Gadget

/-! ## Transport through an injective scope -/

section Transport

variable {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V] [DecidableEq ι] {r : ℕ}

/-- **Transport.** If constraint `j` reads exactly the variables `e 0, …, e (r-1)` (`e`
injective) through a predicate `P`, the local assignments `fibLoc K j` correspond to the
solutions `z : Fin r → Bool` of `P` via `a ↦ a ∘ e`; sums over them (restricted by any condition
`Q` on `a ∘ e`) agree. -/
theorem sum_fibLoc_comp {K : CSP V ι} {j : ι} (e : Fin r ↪ V) (P : (Fin r → Bool) → Bool)
    (hvars : K.vars j = univ.image e) (hcon : ∀ a, K.con j a = P fun k => a (e k))
    {M : Type*} [AddCommMonoid M] (Q : (Fin r → Bool) → Prop) [DecidablePred Q]
    (g : (Fin r → Bool) → M) :
    ∑ a ∈ fibLoc K j with Q (fun k => a (e k)), g (fun k => a (e k)) =
      ∑ z ∈ univ.filter (fun z => P z = true ∧ Q z), g z := by
  have hout : ∀ v, v ∉ K.vars j ↔ ¬ ∃ k, e k = v := by
    intro v
    rw [hvars, mem_image]
    simp
  refine sum_nbij' (fun a k => a (e k)) (fun z => Function.extend e z fun _ => false)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    simp only [mem_filter, fibLoc, mem_univ, true_and] at ha ⊢
    exact ⟨(hcon a) ▸ ha.1.1, ha.2⟩
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    have hcomp : (fun k => Function.extend e z (fun _ => false) (e k)) = z :=
      funext fun k => e.injective.extend_apply z _ k
    simp only [mem_filter, fibLoc, mem_univ, true_and, hcon, hcomp]
    refine ⟨⟨hz.1, fun v hv => ?_⟩, hz.2⟩
    exact Function.extend_apply' _ _ _ ((hout v).1 hv)
  · intro a ha
    simp only [mem_filter, fibLoc, mem_univ, true_and] at ha
    funext v
    by_cases hv : ∃ k, e k = v
    · obtain ⟨k, rfl⟩ := hv
      exact e.injective.extend_apply _ _ k
    · rw [Function.extend_apply' _ _ _ hv, ha.1.2 v ((hout v).2 hv)]
  · intro z _
    exact funext fun k => e.injective.extend_apply z _ k

/-- The counting form of `sum_fibLoc_comp`. -/
theorem card_fibLoc_comp {K : CSP V ι} {j : ι} (e : Fin r ↪ V) (P : (Fin r → Bool) → Bool)
    (hvars : K.vars j = univ.image e) (hcon : ∀ a, K.con j a = P fun k => a (e k))
    (Q : (Fin r → Bool) → Prop) [DecidablePred Q] :
    ((fibLoc K j).filter fun a => Q fun k => a (e k)).card =
      (univ.filter fun z => P z = true ∧ Q z).card := by
  rw [card_eq_sum_ones, card_eq_sum_ones, sum_filter, sum_filter]
  have := sum_fibLoc_comp e P hvars hcon Q (fun _ => (1 : ℕ))
  rwa [sum_filter, sum_filter] at this

end Transport

/-! ## All filters at once -/

section AllFilters

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The curriculum passes every filter of the dictionary (fields in universe `u`): over every
field the cover equations are solvable and there is no GF(q) certificate, and over every
linearly ordered field the half-weight property holds and there is no threshold certificate. -/
def PassesFilters (c : List (Finset α)) : Prop :=
  (∀ (F : Type u) [Field F], CoverSolvable F c ∧ NoLinearCert F c) ∧
    ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F],
      HalfWeight F c ∧ NoThresholdCert F c

end AllFilters

/-! ## Goldreich's `xorAnd` CSP (main result 3) -/

section Goldreich

open OrderNecessity.GoldLocal

variable {n m : ℕ}

/-- Each fibre of `xorAnd` has 16 points. -/
theorem xorAnd_card_fib (b : Bool) :
    (univ.filter fun z : Fin 5 → Bool => xorAnd z = b).card = 16 := by
  revert b; decide

/-- Each fibre of `xorAnd` has all marginals `½`: 8 of its 16 points have `z k = true`. -/
theorem xorAnd_card_marg (b : Bool) (k : Fin 5) :
    (univ.filter fun z : Fin 5 → Bool => xorAnd z = b ∧ z k = true).card = 8 := by
  revert b k; decide

/-- The local solutions of a constraint of `goldK S y`: 16 of them. -/
theorem card_fibLoc_gold (S : Wiring n m) (y : Fin m → Bool) (j : Fin m) :
    (fibLoc (goldK S y) j).card = 16 := by
  have := card_fibLoc_comp (K := goldK S y) (j := j) (S j) (fun z => decide (xorAnd z = y j))
    rfl (fun _ => rfl) (fun _ => True)
  simp only [filter_true, decide_eq_true_eq, and_true] at this
  rw [this, xorAnd_card_fib]

/-- **`xorAnd` is balanced**, for every wiring and every target (scopes are injective, so the
local solutions are the 16 points of the fibre, with marginals 8). -/
theorem gold_balanced (S : Wiring n m) (y : Fin m → Bool) : BalancedCSP (goldK S y) := by
  intro j
  refine ⟨card_pos.1 (by rw [card_fibLoc_gold]; norm_num), fun v hv => ?_⟩
  obtain ⟨k, -, rfl⟩ := mem_image.1 hv
  have := card_fibLoc_comp (K := goldK S y) (j := j) (S j) (fun z => decide (xorAnd z = y j))
    rfl (fun _ => rfl) (fun z => z k = true)
  simp only [decide_eq_true_eq] at this
  rw [this, xorAnd_card_marg, card_fibLoc_gold]

/-- The fibre points used in characteristic 2 (bits `z0 z1 z2 z3 z4`): `00000` for `y_j = 0`;
`10010, 10001, 00011` for `y_j = 1`, whose sum over GF(2) is `00000`. -/
def suppTwo : Bool → Finset (Fin 5 → Bool)
  | false => {![false, false, false, false, false]}
  | true => {![true, false, false, true, false], ![true, false, false, false, true],
      ![false, false, false, true, true]}

/-- `suppTwo b` lies in the fibre of `b` and has odd size. -/
theorem suppTwo_total (b : Bool) :
    ((univ.filter fun z : Fin 5 → Bool => xorAnd z = b).filter (· ∈ suppTwo b)).card % 2 = 1 := by
  revert b; decide

/-- Every coordinate is `true` on an even number of points of `suppTwo b`. -/
theorem suppTwo_marg (b : Bool) (k : Fin 5) :
    ((univ.filter fun z : Fin 5 → Bool => xorAnd z = b ∧ z k = true).filter
      (· ∈ suppTwo b)).card % 2 = 0 := by
  revert b k; decide

theorem natCast_eq_mod_two {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (k : ℕ) :
    (k : R) = ((k % 2 : ℕ) : R) := by
  conv_lhs => rw [← Nat.mod_add_div k 2]
  push_cast
  rw [h2, zero_mul, add_zero]

/-- **GF(2) row for `xorAnd`** (any commutative ring with `2 = 0`): the common point `t = 0`,
with coefficients `1` on `suppTwo (y j)`. -/
theorem gold_coverSolvable_two {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (S : Wiring n m)
    (y : Fin m → Bool) : CoverSolvable R (gadgetCurr (goldK S y)) := by
  refine coverSolvable_of_commonPoint (t := fun _ => 0)
    (c := fun j a => if (fun k => a (S j k)) ∈ suppTwo (y j) then 1 else 0)
    (fun j => ?_) (fun j v hv => ?_)
  · have := sum_fibLoc_comp (K := goldK S y) (j := j) (S j) (fun z => decide (xorAnd z = y j))
      rfl (fun _ => rfl) (fun _ => True) (fun z => if z ∈ suppTwo (y j) then (1 : R) else 0)
    simp only [filter_true, decide_eq_true_eq, and_true] at this
    rw [this, sum_boole, natCast_eq_mod_two h2, suppTwo_total, Nat.cast_one]
  · obtain ⟨k, -, rfl⟩ := mem_image.1 hv
    have := sum_fibLoc_comp (K := goldK S y) (j := j) (S j) (fun z => decide (xorAnd z = y j))
      rfl (fun _ => rfl) (fun z => z k = true)
      (fun z => if z ∈ suppTwo (y j) then (1 : R) else 0)
    simp only [decide_eq_true_eq] at this
    rw [this, sum_boole, natCast_eq_mod_two h2, suppTwo_marg, Nat.cast_zero]

/-- **GF(q) row for `xorAnd`, every field**: characteristic 2 by `gold_coverSolvable_two`;
otherwise the uniform solution (`|fibLoc| = 16 = 2⁴ ≠ 0`). -/
theorem gold_coverSolvable (S : Wiring n m) (y : Fin m → Bool) (F : Type*) [Field F] :
    CoverSolvable F (gadgetCurr (goldK S y)) := by
  by_cases h2 : (2 : F) = 0
  · exact gold_coverSolvable_two h2 S y
  · refine coverSolvable_of_balanced (gold_balanced S y) h2 fun j => ?_
    rw [card_fibLoc_gold]
    have : ((16 : ℕ) : F) = 2 ^ 4 := by norm_num
    rw [this]
    exact pow_ne_zero 4 h2

/-- **The `xorAnd` gadget curricula pass every filter**, for every wiring `S` and target `y`. -/
theorem gold_passesFilters (S : Wiring n m) (y : Fin m → Bool) :
    PassesFilters.{u, _} (gadgetCurr (goldK S y)) :=
  ⟨fun F _ => ⟨gold_coverSolvable S y F,
      noLinearCert_of_coverSolvable (gold_coverSolvable S y F)⟩,
    fun _ _ _ _ => ⟨halfWeight_of_balanced (gold_balanced S y),
      noThresholdCert_of_balanced (gold_balanced S y)⟩⟩

open Classical in
/-- **Filters and depth, random wirings.** With `m ≤ Δn`, `Δ ≥ 1`, `M = ⌈64K⁴⌉` and `n ≥ 720M`
(as in `gadget_depth_linear`): for all but a `128K⁴/n` fraction of the wirings and every target
`y`, the gadget curriculum of the `xorAnd` CSP passes every filter of the dictionary (GF(q) row
over every field, threshold row over every ordered field) **and** every decision tree separating
its arrow-of-time pair has depth `> ⌊n/M⌋`. -/
theorem gadget_filters_depth_linear {Δ : ℝ} (hΔ : 1 ≤ Δ) (hm : (m : ℝ) ≤ Δ * n)
    (hn : 720 * Mc Δ ≤ n) :
    ((univ.filter fun S : Wiring n m => ¬ ∀ y : Fin m → Bool,
        PassesFilters.{u, _} (gadgetCurr (goldK S y)) ∧
          ∀ T : DTree (Port (goldK S y)), Separates T (gadgetCurr (goldK S y)) →
            n / Mc Δ < T.depth).card : ℝ) ≤
      128 * Kc Δ ^ 4 / n * Fintype.card (Wiring n m) := by
  refine le_trans (Nat.cast_le.2 (card_le_card ?_)) (gadget_depth_linear hΔ hm hn)
  intro S hS
  simp only [mem_filter, mem_univ, true_and] at hS ⊢
  exact fun h => hS fun y => ⟨gold_passesFilters S y, fun T hT => h y T hT⟩

end Goldreich

end CspGadgetFilters
