import ArrowPair

/-! # Invariants of the learner and closed tests

Model of `ArrowPair.lean` (namespace `M2`): ports form a finite type `α`, a curriculum `c` is a
list of lessons, a state is a `Finset α`, and a lived step is `w ↦ w ∪ L` with `L ∈ c` and
`L` disjoint from `w`. `arrowA c` (packing unions, the states a lived past produces) and
`arrowB c` (their complements, the states from which the full state can still be lived) form the
arrow-of-time pair.

An **invariant** (`Invariant`) is a set of states that contains the empty state, excludes the full
state and is closed under lived steps. A **closed test** (`ClosedTest`) is a set `F` of states
("a lived future may exist") that contains the full state and satisfies
`w ∪ L ∈ F → w ∈ F` for every lived step; it refutes the curriculum when `∅ ∉ F`.

Main results
1. Invariants. `arrowA_subset` : every invariant contains `arrowA c` (least invariant);
   `invariant_disjoint_arrowB` : every invariant is disjoint from `arrowB c`, so it separates the
   pair (`invariant_separates`); `invariant_arrowA_iff` : `arrowA c` is an invariant iff the
   curriculum has no exact cover of all ports; `invariant_compl_arrowB_iff`,
   `subset_compl_arrowB` : the complement of `arrowB c` is the greatest invariant, under the same
   condition; `exists_invariant_iff` : an invariant exists iff there is no exact cover.
2. Closed tests. `invariant_iff_closedTest_compl`, `closedTest_iff_invariant_compl` : `I ↦ Iᶜ`
   exchanges invariants and refuting closed tests; `closedTest_sound` : a closed test contains
   `arrowB c`.
3. Relaxations. An additive cover relaxation (`Additive`: `R ∅`, and `R (U \ L) → R U` for every
   lesson `L ⊆ U`) gives the closed test `testOf R = {w | R (univ \ w)}`
   (`closedTest_testOf`), hence an invariant as soon as `¬ R univ` (`invariant_of_additive`).
   Instances: exact cover itself (`additive_arrowA`; its test is `arrowB c`), and the cover
   equations of a port set over a field (`CoverEq`, `additive_coverEq`). So unsolvable cover
   equations over a field `K` (for example `ZMod q`) give an invariant (`invariant_of_no_coverEq`),
   and so does a linear certificate (`invariant_of_linear`).

Reading (paper, immediate from 1): `arrowA c` is itself an invariant and every invariant
separates the pair, so for circuit sizes `Sep(arrowA, arrowB) ≤ Inv(c) ≤ size(arrowA c)`. A lower
bound on all invariants is therefore at least as strong as one on `arrowA c`; what invariants add
is closure under lived steps, on every layer of states.
-/

set_option linter.unusedSectionVars false

namespace ArrowInvariant

open scoped List
open Finset M2

variable {α : Type*} [DecidableEq α]

/-! ## One lived step -/

/-- A lived step from a packing union lands in a packing union. -/
theorem union_mem_arrowA {c : List (Finset α)} {w L : Finset α} (hw : w ∈ arrowA c)
    (hL : L ∈ c) (hd : Disjoint L w) : w ∪ L ∈ arrowA c := by
  obtain ⟨P, hP, hdP, rfl⟩ := hw
  by_cases hLP : L ∈ P
  · have hLL : Disjoint L L := Finset.disjoint_of_subset_right (subset_bigU hLP) hd
    rw [(Finset.disjoint_self_iff_empty L).1 hLL, Finset.union_empty]
    exact ⟨P, hP, hdP, rfl⟩
  · refine ⟨L :: P, ?_, ?_, ?_⟩
    · have h := subperm_append_of_disjoint (List.singleton_subperm_iff.2 hL) hP
        (fun M hM => by rw [List.mem_singleton.1 hM]; exact hLP)
      simpa using h
    · exact List.pairwise_cons.2 ⟨fun M hM =>
        Finset.disjoint_of_subset_right (subset_bigU hM) hd, hdP⟩
    · show L ∪ bigU P = bigU P ∪ L
      exact Finset.union_comm _ _

variable [Fintype α]

/-- If a lived step lands in `arrowB c`, it started in `arrowB c`: add the lesson to the packing of
the complement. -/
theorem mem_arrowB_of_union {c : List (Finset α)} {w L : Finset α} (hL : L ∈ c)
    (hd : Disjoint L w) (h : w ∪ L ∈ arrowB c) : w ∈ arrowB c := by
  have h1 : univ \ (w ∪ L) ∪ L ∈ arrowA c :=
    union_mem_arrowA h hL (Finset.disjoint_of_subset_right (Finset.sdiff_subset_sdiff
      (Finset.subset_univ _) Finset.subset_union_right) Finset.disjoint_sdiff)
  have h2 : univ \ (w ∪ L) ∪ L = univ \ w := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, not_or]
    constructor
    · rintro (⟨hxw, -⟩ | hxL)
      · exact hxw
      · exact fun hxw => Finset.disjoint_left.1 hd hxL hxw
    · intro hxw
      by_cases hxL : x ∈ L
      · exact Or.inr hxL
      · exact Or.inl ⟨hxw, hxL⟩
  show univ \ w ∈ arrowA c
  rw [← h2]
  exact h1

/-! ## Invariants and closed tests -/

/-- An invariant: contains the empty state, excludes the full state, closed under lived steps. -/
def Invariant (c : List (Finset α)) (I : Set (Finset α)) : Prop :=
  (∅ : Finset α) ∈ I ∧ (univ : Finset α) ∉ I ∧
    ∀ w L, w ∈ I → L ∈ c → Disjoint L w → w ∪ L ∈ I

/-- A closed test ("a lived future may exist"): contains the full state, and if a lived step from
`w` lands in the test, then `w` is in the test. It refutes the curriculum when `∅ ∉ F`. -/
def ClosedTest (c : List (Finset α)) (F : Set (Finset α)) : Prop :=
  (univ : Finset α) ∈ F ∧ ∀ w L, L ∈ c → Disjoint L w → w ∪ L ∈ F → w ∈ F

/-- **Invariants are complements of refuting closed tests.** -/
theorem invariant_iff_closedTest_compl {c : List (Finset α)} {I : Set (Finset α)} :
    Invariant c I ↔ ClosedTest c Iᶜ ∧ (∅ : Finset α) ∉ Iᶜ := by
  constructor
  · rintro ⟨h0, hu, hcl⟩
    exact ⟨⟨hu, fun w L hL hd h hw => h (hcl w L hw hL hd)⟩, fun h => h h0⟩
  · rintro ⟨⟨hu, hcl⟩, h0⟩
    refine ⟨not_not.1 h0, hu, fun w L hw hL hd => ?_⟩
    by_contra h
    exact hcl w L hL hd h hw

/-- **Refuting closed tests are complements of invariants.** -/
theorem closedTest_iff_invariant_compl {c : List (Finset α)} {F : Set (Finset α)} :
    ClosedTest c F ∧ (∅ : Finset α) ∉ F ↔ Invariant c Fᶜ := by
  rw [invariant_iff_closedTest_compl, compl_compl]

/-- A closed test is pulled back along a packing: if `w ∪ bigU Q` is in the test, so is `w`. -/
theorem ClosedTest.mem_of_packing {c : List (Finset α)} {F : Set (Finset α)}
    (hF : ClosedTest c F) : ∀ (Q : List (Finset α)), Q <+~ c → Q.Pairwise Disjoint →
      ∀ w, Disjoint (bigU Q) w → w ∪ bigU Q ∈ F → w ∈ F
  | [], _, _, w, _, h => by simpa [bigU] using h
  | L :: Q, hQ, hd, w, hdw, h => by
    obtain ⟨hL, hdQ⟩ := List.pairwise_cons.1 hd
    have hLc : L ∈ c := hQ.subset (by simp)
    have hQc : Q <+~ c := (List.sublist_cons_self L Q).subperm.trans hQ
    have hdw' : Disjoint (L ∪ bigU Q) w := hdw
    have hLw : Disjoint L w := Finset.disjoint_of_subset_left Finset.subset_union_left hdw'
    have hQw : Disjoint (bigU Q) (w ∪ L) :=
      Finset.disjoint_union_right.2
        ⟨Finset.disjoint_of_subset_left Finset.subset_union_right hdw', (disjoint_bigU hL).symm⟩
    have h' : (w ∪ L) ∪ bigU Q ∈ F := by
      have e : (w ∪ L) ∪ bigU Q = w ∪ bigU (L :: Q) := by
        show (w ∪ L) ∪ bigU Q = w ∪ (L ∪ bigU Q)
        rw [Finset.union_assoc]
      rw [e]
      exact h
    exact hF.2 w L hLc hLw (hF.mem_of_packing Q hQc hdQ (w ∪ L) hQw h')

/-- **Soundness.** A closed test contains every state with a lived future. -/
theorem closedTest_sound {c : List (Finset α)} {F : Set (Finset α)} (hF : ClosedTest c F) :
    arrowB c ⊆ F := by
  rintro w ⟨Q, hQ, hd, hU⟩
  refine hF.mem_of_packing Q hQ hd w (by rw [hU]; exact Finset.sdiff_disjoint) ?_
  rw [hU, Finset.union_sdiff_of_subset (Finset.subset_univ w)]
  exact hF.1

/-- An invariant contains the union of every packing (induction along the packing). -/
theorem Invariant.bigU_mem {c : List (Finset α)} {I : Set (Finset α)} (hI : Invariant c I) :
    ∀ P : List (Finset α), P <+~ c → P.Pairwise Disjoint → bigU P ∈ I
  | [], _, _ => hI.1
  | L :: P, hP, hd => by
    obtain ⟨hL, hdP⟩ := List.pairwise_cons.1 hd
    have hLc : L ∈ c := hP.subset (by simp)
    have hPc : P <+~ c := (List.sublist_cons_self L P).subperm.trans hP
    have h := hI.2.2 (bigU P) L (hI.bigU_mem P hPc hdP) hLc (disjoint_bigU hL)
    show L ∪ bigU P ∈ I
    rwa [Finset.union_comm]

/-- **Least invariant.** Every invariant contains every packing union. -/
theorem arrowA_subset {c : List (Finset α)} {I : Set (Finset α)} (hI : Invariant c I) :
    arrowA c ⊆ I := by
  rintro w ⟨P, hP, hd, rfl⟩
  exact hI.bigU_mem P hP hd

/-- Every invariant is disjoint from `arrowB c`: from a state with a lived future, closure would
reach the full state. -/
theorem invariant_disjoint_arrowB {c : List (Finset α)} {I : Set (Finset α)}
    (hI : Invariant c I) : Disjoint I (arrowB c) :=
  Set.subset_compl_iff_disjoint_left.1
    (closedTest_sound (invariant_iff_closedTest_compl.1 hI).1)

/-- **Every invariant separates the arrow-of-time pair.** -/
theorem invariant_separates {c : List (Finset α)} {I : Set (Finset α)} (hI : Invariant c I) :
    arrowA c ⊆ I ∧ Disjoint I (arrowB c) :=
  ⟨arrowA_subset hI, invariant_disjoint_arrowB hI⟩

/-- **The greatest invariant.** Every invariant lies in the complement of `arrowB c`. -/
theorem subset_compl_arrowB {c : List (Finset α)} {I : Set (Finset α)} (hI : Invariant c I) :
    I ⊆ (arrowB c)ᶜ :=
  Set.subset_compl_iff_disjoint_right.2 (invariant_disjoint_arrowB hI)

/-- `arrowA c` is an invariant iff the curriculum has no exact cover of all ports. -/
theorem invariant_arrowA_iff (c : List (Finset α)) :
    Invariant c (arrowA c) ↔ ¬ ∃ P, ExactCover c univ P := by
  constructor
  · rintro ⟨-, hu, -⟩ h
    exact hu (mem_arrowA_iff.2 h)
  · intro h
    exact ⟨empty_mem_arrowA c, fun hu => h (mem_arrowA_iff.1 hu),
      fun w L hw hL hd => union_mem_arrowA hw hL hd⟩

/-- The complement of `arrowB c` is an invariant iff the curriculum has no exact cover. -/
theorem invariant_compl_arrowB_iff (c : List (Finset α)) :
    Invariant c (arrowB c)ᶜ ↔ ¬ ∃ P, ExactCover c univ P := by
  have h0 : (∅ : Finset α) ∈ (arrowB c)ᶜ ↔ ¬ ∃ P, ExactCover c univ P := by
    show ¬ (univ \ ∅ ∈ arrowA c) ↔ _
    rw [Finset.sdiff_empty, mem_arrowA_iff]
  constructor
  · exact fun hI => h0.1 hI.1
  · intro h
    exact ⟨h0.2 h, fun hu => hu (univ_mem_arrowB c),
      fun w L hw hL hd hwL => hw (mem_arrowB_of_union hL hd hwL)⟩

/-- An invariant exists iff the curriculum has no exact cover of all ports. -/
theorem exists_invariant_iff (c : List (Finset α)) :
    (∃ I, Invariant c I) ↔ ¬ ∃ P, ExactCover c univ P := by
  constructor
  · rintro ⟨I, hI⟩ h
    exact hI.2.1 (arrowA_subset hI (mem_arrowA_iff.2 h))
  · exact fun h => ⟨arrowA c, (invariant_arrowA_iff c).2 h⟩

/-! ## Relaxations give invariants -/

/-- An additive cover relaxation: the empty set is coverable, and adding a lesson to a coverable
set keeps it coverable. -/
def Additive (c : List (Finset α)) (R : Finset α → Prop) : Prop :=
  R ∅ ∧ ∀ U L, L ∈ c → L ⊆ U → R (U \ L) → R U

/-- The closed test of a relaxation: the states whose complement is coverable. -/
def testOf (R : Finset α → Prop) : Set (Finset α) := {w | R (univ \ w)}

/-- **An additive relaxation gives a closed test.** -/
theorem closedTest_testOf {c : List (Finset α)} {R : Finset α → Prop} (hR : Additive c R) :
    ClosedTest c (testOf R) := by
  refine ⟨?_, fun w L hL hd h => ?_⟩
  · show R (univ \ univ)
    rw [Finset.sdiff_self]
    exact hR.1
  · show R (univ \ w)
    refine hR.2 (univ \ w) L hL (Finset.subset_sdiff.2 ⟨Finset.subset_univ L, hd⟩) ?_
    have e : (univ \ w) \ L = univ \ (w ∪ L) := by
      ext x; simp [not_or]
    rw [e]
    exact h

/-- **A refuting additive relaxation gives an invariant**: the states whose complement is not
coverable. -/
theorem invariant_of_additive {c : List (Finset α)} {R : Finset α → Prop} (hR : Additive c R)
    (h : ¬ R univ) : Invariant c (testOf R)ᶜ := by
  refine closedTest_iff_invariant_compl.1 ⟨closedTest_testOf hR, fun h0 => h ?_⟩
  have h0' : R (univ \ ∅) := h0
  rwa [Finset.sdiff_empty] at h0'

/-- Exact cover is an additive relaxation. -/
theorem additive_arrowA (c : List (Finset α)) : Additive c (· ∈ arrowA c) := by
  refine ⟨empty_mem_arrowA c, fun U L hL hLU h => ?_⟩
  have h1 := union_mem_arrowA h hL Finset.disjoint_sdiff
  rwa [Finset.sdiff_union_of_subset hLU] at h1

/-- The closed test of exact cover is `arrowB c`. -/
theorem testOf_arrowA (c : List (Finset α)) : testOf (· ∈ arrowA c) = arrowB c := rfl

/-- `arrowB c` is a closed test. -/
theorem closedTest_arrowB (c : List (Finset α)) : ClosedTest c (arrowB c) :=
  closedTest_testOf (additive_arrowA c)

/-- The cover equations of a port set `U` over `K`: `∑_{L ∈ c, L ⊆ U, p ∈ L} x L = 1` for every
`p ∈ U` (only the lessons inside `U` take part). -/
def CoverEq (K : Type*) [Field K] (c : List (Finset α)) (U : Finset α) : Prop :=
  ∃ x : Finset α → K, ∀ p ∈ U, ∑ L ∈ c.toFinset with (L ⊆ U ∧ p ∈ L), x L = 1

/-- On all ports, `CoverEq` is the system of `ArrowPair.lean` (`cover_eq_solvable_iff`). -/
theorem coverEq_univ_iff {K : Type*} [Field K] (c : List (Finset α)) :
    CoverEq K c univ ↔ ∃ x : Finset α → K, ∀ p, ∑ L ∈ c.toFinset with p ∈ L, x L = 1 := by
  have e : ∀ p : α, (c.toFinset.filter fun L => L ⊆ univ ∧ p ∈ L) =
      c.toFinset.filter fun L => p ∈ L := fun p =>
    Finset.filter_congr fun L _ => by simp
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, fun p => by rw [← e p]; exact hx p (Finset.mem_univ p)⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, fun p _ => by rw [e p]; exact hx p⟩

/-- **The cover equations over a field are an additive relaxation**: from a solution `x` for
`U \ L`, keep `x` on the lessons inside `U \ L` and put `1` on `L`. -/
theorem additive_coverEq (K : Type*) [Field K] (c : List (Finset α)) :
    Additive c (CoverEq K c) := by
  refine ⟨⟨fun _ => 0, fun p hp => absurd hp (Finset.notMem_empty p)⟩,
    fun U L hL hLU ⟨x, hx⟩ => ?_⟩
  classical
  refine ⟨fun M => (if M ⊆ U \ L then x M else 0) + (if M = L then 1 else 0), fun p hp => ?_⟩
  have hLc : L ∈ c.toFinset := List.mem_toFinset.2 hL
  rw [Finset.sum_filter]
  by_cases hpL : p ∈ L
  · have hterm : ∀ M ∈ c.toFinset, (if M ⊆ U ∧ p ∈ M then
        (if M ⊆ U \ L then x M else 0) + (if M = L then (1 : K) else 0) else 0) =
        if M = L then 1 else 0 := by
      intro M _
      by_cases hML : M = L
      · subst hML
        have hns : ¬ M ⊆ U \ M := fun h => (Finset.mem_sdiff.1 (h hpL)).2 hpL
        simp [hLU, hpL, hns]
      · by_cases hc : M ⊆ U ∧ p ∈ M
        · have hns : ¬ M ⊆ U \ L := fun h => (Finset.mem_sdiff.1 (h hc.2)).2 hpL
          simp [hc, hns, hML]
        · simp [hc, hML]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' c.toFinset L (fun _ => (1 : K))]
    simp [hLc]
  · have hpU : p ∈ U \ L := Finset.mem_sdiff.2 ⟨hp, hpL⟩
    have h1 := hx p hpU
    rw [Finset.sum_filter] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun M _ => ?_
    by_cases hML : M = L
    · subst hML
      simp [hpL]
    · by_cases hc : M ⊆ U \ L ∧ p ∈ M
      · have hMU : M ⊆ U := hc.1.trans Finset.sdiff_subset
        simp [hc, hMU, hML]
      · by_cases hc' : M ⊆ U ∧ p ∈ M
        · have hns : ¬ M ⊆ U \ L := fun h => hc ⟨h, hc'.2⟩
          simp [hc', hns, hML]
        · simp [hc, hc']

/-- **Unsolvable cover equations give an invariant.** Over a field `K`, if the cover equations of
all ports have no solution, the states whose complement has unsolvable cover equations form an
invariant. -/
theorem invariant_of_no_coverEq {K : Type*} [Field K] {c : List (Finset α)}
    (h : ¬ ∃ x : Finset α → K, ∀ p, ∑ L ∈ c.toFinset with p ∈ L, x L = 1) :
    Invariant c (testOf (CoverEq K c))ᶜ :=
  invariant_of_additive (additive_coverEq K c) fun hu => h ((coverEq_univ_iff c).1 hu)

/-- **A linear certificate gives an invariant.** If a weighting `a` over a field sums to zero on
every lesson and has nonzero total, the cover equations of all ports have no solution
(`sum_eq_zero_of_cover_eq`), so the invariant of `invariant_of_no_coverEq` exists. -/
theorem invariant_of_linear {K : Type*} [Field K] {c : List (Finset α)} {a : α → K}
    (ha : ∀ L ∈ c, ∑ p ∈ L, a p = 0) (htot : ∑ p, a p ≠ 0) :
    Invariant c (testOf (CoverEq K c))ᶜ :=
  invariant_of_no_coverEq fun ⟨_, hx⟩ => htot (sum_eq_zero_of_cover_eq ha hx)

end ArrowInvariant
