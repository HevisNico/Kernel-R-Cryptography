import Plurality
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The arrow-of-time pair: decision trees and the separator dictionary

Model of `Plurality.lean` (namespace `M2`): ports form a finite type `α`, lessons are
`Finset α`, a curriculum `c` is a list of lessons, and a packing is a sub-multiset `P <+~ c`
whose lessons are pairwise disjoint, with union `bigU P`.

The **arrow-of-time pair** of a curriculum is

* `arrowA c`: the packing unions, i.e. the states a lived past can produce (a packing `P` lived
  alone ends in `bigU P`; `w ∈ arrowA c ↔ ∃ P, ExactCover c w P`);
* `arrowB c`: their complements, `w ∈ arrowB c ↔ univ \ w ∈ arrowA c`.

A state in both would be read forward as a lived past and backward as the complement of one.
The two sets are disjoint iff the curriculum has no exact cover of all ports
(`arrow_inter_nonempty_iff`). A separator is a test that is true on `arrowA c` and false on
`arrowB c` (or the reverse).

Main results
1. `arrow_inter_nonempty_iff` : `arrowA c ∩ arrowB c` is nonempty iff some packing of the
                                curriculum covers every port (no hypothesis on `c`).
2. `exists_uncovered_of_separates`, `kappaOne_le_depth`, `depth_gt_of_covered` : a decision tree
                                that separates the pair has depth at least `κ₁`, the least size of
                                a set of ports lying in no packing union (all-ones Delayer).
3. The three easy directions of the separator dictionary:
   * local rung, `separates_of_free_port` : a port in no lesson is a depth-1 separator;
   * GF(q) rung, `linear_on_arrowA`, `linear_on_arrowB`, `linear_separates` : a weighting `a`
     (in any commutative monoid, e.g. `ZMod q`) summing to zero on every lesson is zero on
     `arrowA c` and equal to its total on `arrowB c`; `sum_eq_zero_of_cover_eq` : over a
     commutative ring such an `a` has total zero whenever the cover equations
     `∑_{L ∈ c, p ∈ L} x L = 1` have a solution; `cover_eq_solvable_iff` : over a field this is
     an iff (Fredholm alternative);
   * threshold rung, `threshold_separates` : weights `y` with every packing union of weight
     at most `M` and total weight above `2 M` give the threshold gate `[∑_{p∈w} y p > M]`.
-/

namespace M2

open scoped List
open Finset

variable {α : Type*} [DecidableEq α]

/-! ## Packing unions -/

/-- The union of an appended family. (Private: `SwitchRadius.lean` exports the same statement
under the same name.) -/
private theorem bigU_append (P Q : List (Finset α)) : bigU (P ++ Q) = bigU P ∪ bigU Q := by
  ext x; simp only [mem_bigU, List.mem_append, Finset.mem_union]
  constructor
  · rintro ⟨L, hL | hL, hx⟩
    · exact Or.inl ⟨L, hL, hx⟩
    · exact Or.inr ⟨L, hL, hx⟩
  · rintro (⟨L, hL, hx⟩ | ⟨L, hL, hx⟩)
    · exact ⟨L, Or.inl hL, hx⟩
    · exact ⟨L, Or.inr hL, hx⟩

/-- A lesson of a family lies inside its union. -/
theorem subset_bigU {P : List (Finset α)} {L : Finset α} (hL : L ∈ P) : L ⊆ bigU P :=
  fun _ hx => mem_bigU.2 ⟨L, hL, hx⟩

/-- In a packing `L :: P`, the lesson `L` is disjoint from the union of `P`. -/
theorem disjoint_bigU {L : Finset α} {P : List (Finset α)} (h : ∀ M ∈ P, Disjoint L M) :
    Disjoint L (bigU P) := by
  rw [Finset.disjoint_left]
  intro x hxL hxU
  obtain ⟨M, hM, hxM⟩ := mem_bigU.1 hxU
  exact Finset.disjoint_left.1 (h M hM) hxL hxM

/-- Two sub-multisets of a curriculum that share no lesson append to a sub-multiset. (No
distinctness hypothesis on the curriculum is needed.) -/
theorem subperm_append_of_disjoint {c P Q : List (Finset α)} (hP : P <+~ c) (hQ : Q <+~ c)
    (h : ∀ L ∈ P, L ∉ Q) : P ++ Q <+~ c := by
  rw [List.subperm_ext_iff]
  intro L hL
  rw [List.count_append]
  rcases List.mem_append.1 hL with hL | hL
  · rw [List.count_eq_zero_of_not_mem (h L hL), Nat.add_zero]
    exact hP.count_le L
  · have hLP : L ∉ P := fun hLP => h L hLP hL
    rw [List.count_eq_zero_of_not_mem hLP, Nat.zero_add]
    exact hQ.count_le L

/-! ## The arrow-of-time pair -/

/-- The packing unions: the states a lived past of (part of) the curriculum can produce. -/
def arrowA (c : List (Finset α)) : Set (Finset α) :=
  {w | ∃ P, P <+~ c ∧ P.Pairwise Disjoint ∧ bigU P = w}

/-- The complements of packing unions. -/
def arrowB [Fintype α] (c : List (Finset α)) : Set (Finset α) :=
  {w | univ \ w ∈ arrowA c}

theorem mem_arrowA_iff {c : List (Finset α)} {w : Finset α} :
    w ∈ arrowA c ↔ ∃ P, ExactCover c w P := Iff.rfl

/-- The empty state is a packing union (of the empty packing). -/
theorem empty_mem_arrowA (c : List (Finset α)) : (∅ : Finset α) ∈ arrowA c :=
  ⟨[], List.nil_subperm, List.Pairwise.nil, rfl⟩

/-- The full state is in `arrowB`: it is the complement of the empty packing union. -/
theorem univ_mem_arrowB [Fintype α] (c : List (Finset α)) : (univ : Finset α) ∈ arrowB c := by
  show univ \ univ ∈ arrowA c
  rw [Finset.sdiff_self]
  exact empty_mem_arrowA c

/-- **The pair meets iff all ports have an exact cover.** A state lies in both `arrowA c` and
`arrowB c` iff some packing of the curriculum covers every port. Given packings `P` (union `w`)
and `Q` (union `univ \ w`), drop from `Q` the lessons already in `P`: such a lesson lies inside
both `w` and `univ \ w`, so it is empty and covers nothing. What is left of `Q` shares no lesson
with `P`, so `P ++ Q'` is a sub-multiset of the curriculum, a packing, with union `univ`. No
hypothesis on the curriculum is needed (nonempty or distinct lessons). -/
theorem arrow_inter_nonempty_iff [Fintype α] (c : List (Finset α)) :
    (arrowA c ∩ arrowB c).Nonempty ↔ ∃ P, ExactCover c univ P := by
  constructor
  · rintro ⟨w, ⟨P, hP, hdP, rfl⟩, ⟨Q, hQ, hdQ, hUQ⟩⟩
    set Q' := Q.filter (fun L => L ∉ P) with hQ'
    have hQ'Q : Q' <+ Q := List.filter_sublist
    have hnot : ∀ L ∈ P, L ∉ Q' := fun L hL hL' =>
      (decide_eq_true_iff.1 (List.mem_filter.1 hL').2) hL
    refine ⟨P ++ Q', subperm_append_of_disjoint hP (hQ'Q.subperm.trans hQ) hnot,
      List.pairwise_append.2 ⟨hdP, hdQ.sublist hQ'Q, fun L hL M hM => ?_⟩, ?_⟩
    · have hM : M ⊆ univ \ bigU P := hUQ ▸ subset_bigU (hQ'Q.subset hM)
      exact Finset.disjoint_of_subset_left (subset_bigU hL)
        (Finset.disjoint_of_subset_right hM Finset.disjoint_sdiff)
    · rw [bigU_append]
      refine Finset.eq_univ_of_forall fun x => ?_
      by_cases hx : x ∈ bigU P
      · exact Finset.mem_union_left _ hx
      · have hxQ : x ∈ bigU Q := by rw [hUQ]; exact Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hx⟩
        obtain ⟨L, hL, hxL⟩ := mem_bigU.1 hxQ
        have hLP : L ∉ P := fun hLP => hx (subset_bigU hLP hxL)
        exact Finset.mem_union_right _
          (subset_bigU (List.mem_filter.2 ⟨hL, decide_eq_true hLP⟩) hxL)
  · rintro ⟨P, hP, hdP, hU⟩
    exact ⟨univ, ⟨P, hP, hdP, hU⟩, univ_mem_arrowB c⟩

/-- The pair is disjoint iff the curriculum has no exact cover of all ports. -/
theorem arrow_disjoint_iff [Fintype α] (c : List (Finset α)) :
    Disjoint (arrowA c) (arrowB c) ↔ ¬ ∃ P, ExactCover c univ P := by
  rw [← arrow_inter_nonempty_iff, Set.not_nonempty_iff_eq_empty, Set.disjoint_iff_inter_eq_empty]

/-! ## Decision trees -/

/-- A decision tree on states `w : Finset α`. Convention: `node p t₀ t₁` queries port `p` and
continues with `t₁` if `p ∈ w` (answer 1) and with `t₀` if `p ∉ w` (answer 0). -/
inductive DTree (α : Type*)
  | leaf : Bool → DTree α
  | node : α → DTree α → DTree α → DTree α

namespace DTree

/-- The value of a decision tree on a state. -/
def eval : DTree α → Finset α → Bool
  | leaf b, _ => b
  | node p t₀ t₁, w => if p ∈ w then eval t₁ w else eval t₀ w

/-- The depth of a decision tree: the longest number of queries on a path. -/
def depth : DTree α → ℕ
  | leaf _ => 0
  | node _ t₀ t₁ => max (depth t₀) (depth t₁) + 1

/-- The ports queried along the path followed by the state `w`. -/
def path : DTree α → Finset α → Finset α
  | leaf _, _ => ∅
  | node p t₀ t₁, w => insert p (if p ∈ w then path t₁ w else path t₀ w)

/-- A path queries at most `depth` ports. -/
theorem card_path_le : ∀ (T : DTree α) (w : Finset α), (T.path w).card ≤ T.depth
  | leaf _, _ => by simp [path]
  | node p t₀ t₁, w => by
    unfold path depth
    refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    split_ifs
    · exact (card_path_le t₁ w).trans (le_max_right _ _)
    · exact (card_path_le t₀ w).trans (le_max_left _ _)

/-- **Agreement on a path.** Two states that agree on every port queried along the path of the
first one follow the same path, hence get the same value. -/
theorem eval_eq_of_agree : ∀ (T : DTree α) {w w' : Finset α},
    (∀ p ∈ T.path w, (p ∈ w ↔ p ∈ w')) → T.eval w = T.eval w'
  | leaf _, _, _, _ => rfl
  | node p t₀ t₁, w, w', h => by
    have hp : p ∈ w ↔ p ∈ w' := h p (by unfold path; exact Finset.mem_insert_self _ _)
    unfold eval
    by_cases hw : p ∈ w
    · have hw' : p ∈ w' := hp.1 hw
      rw [ite_eq_left hw, ite_eq_left hw']
      refine eval_eq_of_agree t₁ fun q hq => h q ?_
      unfold path; rw [ite_eq_left hw]; exact Finset.mem_insert_of_mem hq
    · have hw' : p ∉ w' := fun h' => hw (hp.2 h')
      rw [ite_eq_right hw, ite_eq_right hw']
      refine eval_eq_of_agree t₀ fun q hq => h q ?_
      unfold path; rw [ite_eq_right hw]; exact Finset.mem_insert_of_mem hq

end DTree

open DTree

/-- A decision tree separates the arrow-of-time pair: true on `arrowA c`, false on `arrowB c`. -/
def Separates [Fintype α] (T : DTree α) (c : List (Finset α)) : Prop :=
  (∀ w ∈ arrowA c, T.eval w = true) ∧ ∀ w ∈ arrowB c, T.eval w = false

/-- A set of ports is covered when it lies inside some packing union. -/
def Covered (c : List (Finset α)) (S : Finset α) : Prop :=
  ∃ P, P <+~ c ∧ P.Pairwise Disjoint ∧ S ⊆ bigU P

/-- `κ₁`: the least size of a set of ports that lies in no packing union (`0` if every set of
ports is covered, i.e. if all ports have an exact cover). -/
noncomputable def kappaOne (c : List (Finset α)) : ℕ :=
  sInf {k | ∃ S : Finset α, S.card = k ∧ ¬ Covered c S}

/-- **Theorem 1 (all-ones Delayer).** If a decision tree separates the arrow-of-time pair, the
ports `S` it queries on the full state form a set of at most `depth` ports lying in no packing
union. The full state is in `arrowB c`, so its leaf is `false`. If `S ⊆ bigU P` for a packing
`P`, then the state `bigU P ∈ arrowA c` answers 1 on every port of `S`, follows the same path and
reaches the same leaf, which must be `true`. -/
theorem exists_uncovered_of_separates [Fintype α] {T : DTree α} {c : List (Finset α)}
    (hT : Separates T c) :
    ∃ S : Finset α, S.card ≤ T.depth ∧ ∀ P, P <+~ c → P.Pairwise Disjoint → ¬ S ⊆ bigU P := by
  refine ⟨T.path univ, card_path_le T univ, fun P hP hdP hS => ?_⟩
  have h1 : T.eval univ = false := hT.2 univ (univ_mem_arrowB c)
  have h2 : T.eval (bigU P) = true := hT.1 _ ⟨P, hP, hdP, rfl⟩
  have h3 : T.eval univ = T.eval (bigU P) :=
    eval_eq_of_agree T fun p hp => ⟨fun _ => hS hp, fun _ => Finset.mem_univ p⟩
  rw [h1, h2] at h3
  exact Bool.false_ne_true h3

/-- **Depth ≥ κ₁.** Every decision tree that separates the arrow-of-time pair has depth at least
`κ₁`. -/
theorem kappaOne_le_depth [Fintype α] {T : DTree α} {c : List (Finset α)}
    (hT : Separates T c) : kappaOne c ≤ T.depth := by
  obtain ⟨S, hS, hunc⟩ := exists_uncovered_of_separates hT
  have hmem : S.card ∈ {k | ∃ S : Finset α, S.card = k ∧ ¬ Covered c S} :=
    ⟨S, rfl, fun ⟨P, hP, hdP, hsub⟩ => hunc P hP hdP hsub⟩
  exact (Nat.sInf_le hmem).trans hS

/-- **Depth > k.** If every set of at most `k` ports lies inside some packing union, every
decision tree that separates the arrow-of-time pair has depth greater than `k`. -/
theorem depth_gt_of_covered [Fintype α] {T : DTree α} {c : List (Finset α)} {k : ℕ}
    (hcov : ∀ S : Finset α, S.card ≤ k → Covered c S) (hT : Separates T c) : k < T.depth := by
  obtain ⟨S, hS, hunc⟩ := exists_uncovered_of_separates hT
  by_contra hk
  obtain ⟨P, hP, hdP, hsub⟩ := hcov S (hS.trans (Nat.le_of_not_lt hk))
  exact hunc P hP hdP hsub

/-! ## The separator dictionary: local rung -/

/-- A port in no lesson is missed by every packing union. -/
theorem not_mem_of_arrowA {c : List (Finset α)} {p : α} (hp : ∀ L ∈ c, p ∉ L) {w : Finset α}
    (hw : w ∈ arrowA c) : p ∉ w := by
  obtain ⟨P, hP, -, rfl⟩ := hw
  intro hpw
  obtain ⟨L, hL, hpL⟩ := mem_bigU.1 hpw
  exact hp L (hP.subset hL) hpL

/-- A port in no lesson lies in every complement of a packing union. -/
theorem mem_of_arrowB [Fintype α] {c : List (Finset α)} {p : α} (hp : ∀ L ∈ c, p ∉ L)
    {w : Finset α} (hw : w ∈ arrowB c) : p ∈ w := by
  by_contra hpw
  exact not_mem_of_arrowA hp hw (Finset.mem_sdiff.2 ⟨Finset.mem_univ p, hpw⟩)

/-- **Local rung.** If the port `p` lies in no lesson, the depth-1 tree that queries `p` and
answers `true` iff `p ∉ w` separates the arrow-of-time pair. -/
theorem separates_of_free_port [Fintype α] {c : List (Finset α)} {p : α}
    (hp : ∀ L ∈ c, p ∉ L) : Separates (node p (leaf true) (leaf false)) c := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · simp [eval, not_mem_of_arrowA hp hw]
  · simp [eval, mem_of_arrowB hp hw]

omit [DecidableEq α] in
/-- The local separator has depth 1. -/
theorem depth_free_port (p : α) : (node p (leaf true) (leaf false)).depth = 1 := rfl

/-! ## The separator dictionary: GF(q) rung -/

/-- Over a packing, a weighting adds up lesson by lesson. -/
theorem sum_bigU {R : Type*} [AddCommMonoid R] (a : α → R) :
    ∀ {P : List (Finset α)}, P.Pairwise Disjoint →
      ∑ p ∈ bigU P, a p = (P.map fun L => ∑ p ∈ L, a p).sum
  | [], _ => by simp [bigU]
  | L :: P, h => by
    obtain ⟨hL, hP⟩ := List.pairwise_cons.1 h
    rw [bigU, Finset.sum_union (disjoint_bigU hL), sum_bigU a hP, List.map_cons, List.sum_cons]

/-- A weighting that sums to zero on every lesson sums to zero on every packing union. -/
theorem sum_bigU_eq_zero {R : Type*} [AddCommMonoid R] {a : α → R} {c P : List (Finset α)}
    (ha : ∀ L ∈ c, ∑ p ∈ L, a p = 0) (hP : P <+~ c) (hdP : P.Pairwise Disjoint) :
    ∑ p ∈ bigU P, a p = 0 := by
  rw [sum_bigU a hdP]
  exact List.sum_eq_zero fun x hx => by
    obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hx
    exact ha L (hP.subset hL)

/-- **GF(q) rung, on `arrowA`.** A weighting `a` (in any commutative monoid, e.g. `ZMod q`) that
sums to zero on every lesson sums to zero on every packing union. -/
theorem linear_on_arrowA {R : Type*} [AddCommMonoid R] {a : α → R} {c : List (Finset α)}
    (ha : ∀ L ∈ c, ∑ p ∈ L, a p = 0) {w : Finset α} (hw : w ∈ arrowA c) :
    ∑ p ∈ w, a p = 0 := by
  obtain ⟨P, hP, hdP, rfl⟩ := hw
  exact sum_bigU_eq_zero ha hP hdP

/-- **GF(q) rung, on `arrowB`.** Under the same hypothesis, `a` sums to its total on every
complement of a packing union. -/
theorem linear_on_arrowB [Fintype α] {R : Type*} [AddCommMonoid R] {a : α → R}
    {c : List (Finset α)} (ha : ∀ L ∈ c, ∑ p ∈ L, a p = 0) {w : Finset α} (hw : w ∈ arrowB c) :
    ∑ p ∈ w, a p = ∑ p, a p := by
  have h := Finset.sum_sdiff (f := a) (Finset.subset_univ w)
  rw [linear_on_arrowA ha hw, zero_add] at h
  exact h

/-- **GF(q) rung, separation.** If `a` sums to zero on every lesson and its total is nonzero,
the linear form `w ↦ ∑_{p∈w} a p` is zero on `arrowA c` and nonzero on `arrowB c`. -/
theorem linear_separates [Fintype α] {R : Type*} [AddCommMonoid R] {a : α → R}
    {c : List (Finset α)} (ha : ∀ L ∈ c, ∑ p ∈ L, a p = 0) (htot : ∑ p, a p ≠ 0) :
    (∀ w ∈ arrowA c, ∑ p ∈ w, a p = 0) ∧ ∀ w ∈ arrowB c, ∑ p ∈ w, a p ≠ 0 :=
  ⟨fun _ hw => linear_on_arrowA ha hw, fun _ hw => by rw [linear_on_arrowB ha hw]; exact htot⟩

/-- A linear certificate rules out an exact cover of all ports. -/
theorem no_exactCover_of_linear [Fintype α] {R : Type*} [AddCommMonoid R] {a : α → R}
    {c : List (Finset α)} (ha : ∀ L ∈ c, ∑ p ∈ L, a p = 0) (htot : ∑ p, a p ≠ 0) :
    ¬ ∃ P, ExactCover c univ P := by
  rintro ⟨P, hP, hdP, hU⟩
  apply htot
  have h := sum_bigU_eq_zero ha hP hdP
  rwa [hU] at h

/-- **GF(q) rung, double counting.** If `a` sums to zero on every lesson and the cover equations
`∑_{L ∈ c, p ∈ L} x L = 1` (one per port) have a solution `x` over the commutative ring `R`, then
the total of `a` is zero. -/
theorem sum_eq_zero_of_cover_eq [Fintype α] {R : Type*} [CommRing R] {a : α → R}
    {c : List (Finset α)} (ha : ∀ L ∈ c, ∑ p ∈ L, a p = 0) {x : Finset α → R}
    (hx : ∀ p, ∑ L ∈ c.toFinset with p ∈ L, x L = 1) : ∑ p, a p = 0 := by
  calc ∑ p, a p = ∑ p, a p * ∑ L ∈ c.toFinset with p ∈ L, x L := by simp [hx]
    _ = ∑ p, ∑ L ∈ c.toFinset, if p ∈ L then a p * x L else 0 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_filter, Finset.mul_sum]
        exact Finset.sum_congr rfl fun L _ => by split_ifs <;> simp
    _ = ∑ L ∈ c.toFinset, ∑ p, if p ∈ L then a p * x L else 0 := Finset.sum_comm
    _ = ∑ L ∈ c.toFinset, (∑ p ∈ L, a p) * x L := by
        refine Finset.sum_congr rfl fun L _ => ?_
        rw [Finset.sum_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = 0 := Finset.sum_eq_zero fun L hL => by rw [ha L (List.mem_toFinset.1 hL), zero_mul]

/-- An exact cover of all ports solves the cover equations over every commutative ring: take
`x L = 1` on the lessons of the cover and `0` elsewhere. -/
theorem cover_eq_of_exactCover [Fintype α] {R : Type*} [CommRing R] {c P : List (Finset α)}
    (hP : ExactCover c univ P) (p : α) :
    ∑ L ∈ c.toFinset with p ∈ L, (if L ∈ P then (1 : R) else 0) = 1 := by
  obtain ⟨hsub, hd, hU⟩ := hP
  have hp : p ∈ bigU P := hU ▸ Finset.mem_univ p
  obtain ⟨L₀, hL₀, hpL₀⟩ := mem_bigU.1 hp
  rw [Finset.sum_boole]
  have hone : ({L ∈ c.toFinset | p ∈ L}.filter (· ∈ P)) = {L₀} := by
    ext L
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨-, hpL⟩, hL⟩
      by_contra hne
      exact Finset.disjoint_left.1 (hd.forall hL hL₀ hne) hpL hpL₀
    · rintro rfl
      exact ⟨⟨hsub.subset hL₀, hpL₀⟩, hL₀⟩
  rw [hone, Finset.card_singleton, Nat.cast_one]

/-- **GF(q) rung, Fredholm alternative.** Over a field `K`, if the cover equations
`∑_{L ∈ c, p ∈ L} x L = 1` have no solution, some weighting `a` sums to zero on every lesson and
has nonzero total. (The all-ones vector is not in the span of the lesson indicators, so a linear
form kills the span and not the all-ones vector.) -/
theorem exists_linear_of_no_cover_eq [Fintype α] {K : Type*} [Field K] {c : List (Finset α)}
    (h : ¬ ∃ x : Finset α → K, ∀ p, ∑ L ∈ c.toFinset with p ∈ L, x L = 1) :
    ∃ a : α → K, (∀ L ∈ c, ∑ p ∈ L, a p = 0) ∧ ∑ p, a p ≠ 0 := by
  let v : c.toFinset → (α → K) := fun L p => if p ∈ L.1 then 1 else 0
  let W : Submodule K (α → K) := Submodule.span K (Set.range v)
  have h1 : (fun _ => (1 : K)) ∉ W := by
    intro hW
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hW
    refine h ⟨fun L => if hL : L ∈ c.toFinset then g ⟨L, hL⟩ else 0, fun p => ?_⟩
    have hp := congrFun hg p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, mul_ite, mul_one, mul_zero] at hp
    rw [← hp, Finset.sum_filter, ← Finset.sum_coe_sort c.toFinset]
    refine Finset.sum_congr rfl fun L _ => ?_
    simp
  obtain ⟨f, hf1, hf2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h1 inferInstance
  let a : α → K := fun p => f (fun j => if p = j then 1 else 0)
  have hfa : ∀ u : α → K, f u = ∑ p, u p * a p := by
    intro u
    conv_lhs => rw [pi_eq_sum_univ u]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, a]
  refine ⟨a, fun L hL => ?_, ?_⟩
  · have hmem : v ⟨L, List.mem_toFinset.2 hL⟩ ∈ W := Submodule.subset_span ⟨_, rfl⟩
    have h0 : f (v ⟨L, List.mem_toFinset.2 hL⟩) = 0 := by
      have : f (v ⟨L, List.mem_toFinset.2 hL⟩) ∈ W.map f := Submodule.mem_map_of_mem hmem
      rwa [hf2, Submodule.mem_bot] at this
    rw [hfa] at h0
    rw [← h0]
    simp only [v, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  · rw [hfa] at hf1
    simpa using hf1

/-- **GF(q) rung, dictionary.** Over a field `K` (e.g. `ZMod q`, `q` prime), the cover equations
have a solution iff no weighting sums to zero on every lesson with nonzero total. -/
theorem cover_eq_solvable_iff [Fintype α] {K : Type*} [Field K] {c : List (Finset α)} :
    (∃ x : Finset α → K, ∀ p, ∑ L ∈ c.toFinset with p ∈ L, x L = 1) ↔
      ¬ ∃ a : α → K, (∀ L ∈ c, ∑ p ∈ L, a p = 0) ∧ ∑ p, a p ≠ 0 := by
  constructor
  · rintro ⟨x, hx⟩ ⟨a, ha, htot⟩
    exact htot (sum_eq_zero_of_cover_eq ha hx)
  · intro h
    by_contra hx
    exact h (exists_linear_of_no_cover_eq hx)

/-! ## The separator dictionary: threshold rung -/

/-- **Threshold rung.** Let `y` be weights in an ordered field and `M` a bound on the weight of
every packing union, with total weight above `2 M`. Then the weight `w ↦ ∑_{p∈w} y p` is at most
`M` on `arrowA c` and above `M` on `arrowB c`: the threshold gate `[∑_{p∈w} y p > M]` separates
the pair (it is false on `arrowA c` and true on `arrowB c`). -/
theorem threshold_separates [Fintype α] {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {y : α → K} {M : K} {c : List (Finset α)}
    (hM : ∀ P, P <+~ c → P.Pairwise Disjoint → ∑ p ∈ bigU P, y p ≤ M)
    (htot : 2 * M < ∑ p, y p) :
    (∀ w ∈ arrowA c, ∑ p ∈ w, y p ≤ M) ∧ ∀ w ∈ arrowB c, M < ∑ p ∈ w, y p := by
  refine ⟨fun w ⟨P, hP, hdP, hU⟩ => hU ▸ hM P hP hdP, fun w ⟨P, hP, hdP, hU⟩ => ?_⟩
  have h1 := hM P hP hdP
  rw [hU] at h1
  have h2 := Finset.sum_sdiff (f := y) (Finset.subset_univ w)
  linarith

/-! ## Examples -/

/-- The triangle on 3 ports has no exact cover: the all-ones weighting over `ZMod 2` sums to
zero on every edge and to 1 in total. -/
example : ¬ ∃ P, ExactCover ([{0, 1}, {1, 2}, {0, 2}] : List (Finset (Fin 3))) univ P :=
  no_exactCover_of_linear (a := fun _ => (1 : ZMod 2)) (by decide) (by decide)

/-- On 3 ports with one lesson `{0, 1}`, port 2 is free: querying it separates the pair. -/
example : Separates (node (2 : Fin 3) (leaf true) (leaf false)) [{0, 1}] :=
  separates_of_free_port (by decide)

end M2
