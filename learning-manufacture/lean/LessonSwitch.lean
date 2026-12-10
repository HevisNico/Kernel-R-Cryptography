import ArrowPair

/-! # Lesson switching: restrictions of a separator by lesson blocks

This file works in the model of `ArrowPair.lean` (namespace `M2`): ports form a finite type `α`,
a curriculum `c` is a list of lessons (`Finset α`), a packing is a sub-multiset of pairwise
disjoint lessons, `arrowA c` is the set of packing unions and `arrowB c` the set of their
complements in `univ` (`w ∈ arrowB c ↔ univ \ w ∈ arrowA c`).

Setting. A separator of the pair, orientation "lived past = in `S`", is a set of states `S` with
`arrowA c ⊆ S` and `S ∩ arrowB c = ∅` (`IsSeparator c S`); in Boolean form, a test
`D : Finset α → Bool` that is `true` on `arrowA c` and `false` on `arrowB c`
(`IsBoolSeparator c D`). Fix a lesson `L ∈ c`. The residual curriculum `residual c L` is the
list of the lessons of `c` disjoint from `L` (`c.filter (fun M => Disjoint M L)`); its lessons
live in `univ \ L`. More generally `residual c B` keeps the lessons disjoint from a set `B`.

Main results
1. `past_case` : if `x ∈ arrowA (residual c L)`, then `x` is disjoint from `L`, `x ∈ arrowA c`
   and `x ∪ L ∈ arrowA c`.
2. `future_case` : if `x` is disjoint from `L` and `(univ \ L) \ x ∈ arrowA (residual c L)`,
   then `x ∈ arrowB c` and `x ∪ L ∈ arrowB c`. The two complement identities are `compl_off` :
   `univ \ x = ((univ \ L) \ x) ∪ L` (state "`L` off", for `x` disjoint from `L`) and
   `compl_on` : `univ \ (x ∪ L) = (univ \ L) \ x` (state "`L` on"); both right-hand sides are
   packing unions of `c`, since `L ∈ c` is disjoint from the lessons of `residual c L`
   (`union_mem_arrowA` : two disjoint packing unions have a packing union as their union).
3. `separator_switch` : for a separator `S` and every `x` disjoint from `L` with
   `x ∈ arrowA (residual c L)` or `(univ \ L) \ x ∈ arrowA (residual c L)`,
   `x ∈ S ↔ x ∪ L ∈ S`. Boolean form: `IsBoolSeparator.switch` (`D (x ∪ L) = D x`), through
   `IsBoolSeparator.isSeparator`. Restriction form, `restrict_separates` : both restrictions of
   `S` to the states that agree on `L`, `y ↦ [y ∈ S]` ("`L` off") and `y ↦ [y ∪ L ∈ S]`
   ("`L` on"), are true on `arrowA (residual c L)` and false on the residual complements
   `{y | Disjoint y L ∧ (univ \ L) \ y ∈ arrowA (residual c L)}`.
4. `separator_family` : for a finite family `F` of pairwise disjoint lessons of `c`
   (`∀ L ∈ F, L ∈ c`, `(F : Set (Finset α)).PairwiseDisjoint id`), with union `U = F.biUnion id`
   and residual curriculum `c.filter (fun M => ∀ L ∈ F, Disjoint M L)` (the lessons disjoint from
   all of them), every `x` disjoint from `U` that is a residual packing union, or whose
   complement `(univ \ U) \ x` in `univ \ U` is one, satisfies
   `x ∪ T.biUnion id ∈ S ↔ x ∈ S` for every sub-family `T ⊆ F`: the value of the separator does
   not depend on how the lessons of `F` are split between past and future. Boolean form:
   `IsBoolSeparator.family`. Behind it: `biUnion_mem_arrowA` (the union of a pairwise disjoint
   family of lessons is a packing union), `family_split`, and the block lemmas
   `union_mem_arrowA_of_residual`, `union_mem_arrowB_of_residual` (for disjoint packing unions
   `U` (on) and `V` (off) and a sub-curriculum `c'` whose lessons avoid `U`: `x ∈ arrowA c'`
   gives `x ∪ U ∈ arrowA c`, and `(univ \ (U ∪ V)) \ x ∈ arrowA c'` with `x` disjoint from `V`
   gives `x ∪ U ∈ arrowB c`).
5. Calibration on the odd cycle. `cycleCurriculum k` : ports `Fin (2k+1)`, lessons the edges
   `{i, i + 1}` (indices mod `2k+1`), each of size 2 for `k ≥ 1` (`card_edge`).
   `even_card_of_mem_arrowA` : every packing union has even cardinality;
   `odd_card_of_mem_arrowB` : every element of `arrowB` has odd cardinality (both from the
   GF(2) weighting `1` of `ArrowPair.lean`, `linear_on_arrowA`, `linear_on_arrowB`).
   `parity_isSeparator`, `parity_isBoolSeparator` : the parity of the state separates the pair,
   for every `k ≥ 1`. `parity_switch` : adding an edge to a disjoint state keeps its parity, for
   every such state.

Reading. Restrictions of a separator by lesson blocks are separators of the residual curriculum:
fix a block of pairwise disjoint lessons, each lesson entirely in the state (lived past) or
entirely out of it (future); on the remaining ports, the separator restricted to that block
value is true on the packing unions of the residual curriculum and false on their complements in
the remaining ports, so on these states its value does not depend on how the block is split
between past and future. This is
the elementary case of the pinned splits of `last-gate/CIRCUIT-RUNGS.md` §2, where part of the
state is fixed and the rest is read as a smaller separation problem; here the fixed part is a
block of whole lessons and the smaller problem is the arrow-of-time pair of the residual
curriculum. The odd cycle shows that the identities alone give no lower bound: on the odd cycle
the parity of the state is a separator, so it satisfies every identity of 3 and 4 (and
`parity_switch` holds with no hypothesis on the state), while parity is a single GF(2) linear
form, the GF(q) rung of `ArrowPair.lean`. A lower bound must use more than these identities.

The case `k = 0` is excluded in 5: on `Fin 1` the only "edge" is the singleton `{0}`, the
curriculum `[{0}]` has an exact cover of all ports, and the pair meets.
-/

namespace LessonSwitch

open Finset M2
open scoped List

variable {α : Type*} [DecidableEq α]

/-! ## Closure properties of the packing unions -/

/-- A packing union of a sub-curriculum is a packing union of the curriculum. -/
theorem arrowA_mono {c c' : List (Finset α)} (h : c' <+~ c) : arrowA c' ⊆ arrowA c := by
  rintro w ⟨P, hP, hdP, rfl⟩
  exact ⟨P, hP.trans h, hdP, rfl⟩

/-- A lesson is a packing union (of the packing made of it alone). -/
theorem mem_arrowA_of_mem {c : List (Finset α)} {L : Finset α} (hL : L ∈ c) : L ∈ arrowA c :=
  ⟨[L], List.singleton_subperm_iff.2 hL, List.pairwise_singleton _ _, by simp [bigU]⟩

/-- A packing union of a curriculum whose lessons all avoid `B` avoids `B`. -/
theorem disjoint_of_mem_arrowA {c' : List (Finset α)} {B x : Finset α}
    (hdis : ∀ M ∈ c', Disjoint M B) (hx : x ∈ arrowA c') : Disjoint x B := by
  obtain ⟨P, hP, -, rfl⟩ := hx
  exact (disjoint_bigU fun M hM => (hdis M (hP.subset hM)).symm).symm

/-- **Disjoint unions.** The union of two disjoint packing unions is a packing union. Given
packings `P` (union `a`) and `Q` (union `b`), drop from `Q` the lessons that also lie in `P`:
such a lesson lies inside `a ∩ b = ∅`, so it is empty and covers nothing. What is left of `Q`
shares no lesson with `P`, so `P ++ Q'` is a sub-multiset of the curriculum (no distinctness
hypothesis is needed), and it is a packing with union `a ∪ b`. -/
theorem union_mem_arrowA {c : List (Finset α)} {a b : Finset α} (ha : a ∈ arrowA c)
    (hb : b ∈ arrowA c) (hab : Disjoint a b) : a ∪ b ∈ arrowA c := by
  obtain ⟨P, hP, hdP, rfl⟩ := ha
  obtain ⟨Q, hQ, hdQ, rfl⟩ := hb
  set Q' := Q.filter (fun L => L ∉ P)
  have hQ'Q : Q' <+ Q := List.filter_sublist
  have hnot : ∀ L ∈ P, L ∉ Q' := fun L hL hL' =>
    (decide_eq_true_iff.1 (List.mem_filter.1 hL').2) hL
  refine ⟨P ++ Q', subperm_append_of_disjoint hP (hQ'Q.subperm.trans hQ) hnot,
    List.pairwise_append.2 ⟨hdP, hdQ.sublist hQ'Q, fun L hL M hM => ?_⟩, ?_⟩
  · exact Finset.disjoint_of_subset_left (subset_bigU hL)
      (Finset.disjoint_of_subset_right (subset_bigU (hQ'Q.subset hM)) hab)
  · ext p
    simp only [Finset.mem_union, mem_bigU, List.mem_append]
    constructor
    · rintro ⟨L, hL | hL, hp⟩
      · exact Or.inl ⟨L, hL, hp⟩
      · exact Or.inr ⟨L, hQ'Q.subset hL, hp⟩
    · rintro (⟨L, hL, hp⟩ | ⟨L, hL, hp⟩)
      · exact ⟨L, Or.inl hL, hp⟩
      · by_cases hLP : L ∈ P
        · exact absurd (subset_bigU hL hp) (Finset.disjoint_left.1 hab (subset_bigU hLP hp))
        · exact ⟨L, Or.inr (List.mem_filter.2 ⟨hL, decide_eq_true hLP⟩), hp⟩

/-- **Families of lessons.** The union of a pairwise disjoint finite family of lessons of the
curriculum is a packing union. -/
theorem biUnion_mem_arrowA {c : List (Finset α)} {F : Finset (Finset α)} (hF : ∀ L ∈ F, L ∈ c)
    (hpd : (F : Set (Finset α)).PairwiseDisjoint id) : F.biUnion id ∈ arrowA c := by
  induction F using Finset.induction_on with
  | empty => rw [Finset.biUnion_empty]; exact empty_mem_arrowA c
  | insert L F hLF ih =>
    rw [Finset.biUnion_insert]
    refine union_mem_arrowA (mem_arrowA_of_mem (hF L (Finset.mem_insert_self L F)))
      (ih (fun M hM => hF M (Finset.mem_insert_of_mem hM))
        (hpd.subset (Finset.coe_subset.2 (Finset.subset_insert L F)))) ?_
    rw [Finset.disjoint_biUnion_right]
    intro M hM
    exact hpd (Finset.mem_coe.2 (Finset.mem_insert_self L F))
      (Finset.mem_coe.2 (Finset.mem_insert_of_mem hM)) (fun h => hLF (h ▸ hM))

/-! ## Block lemmas -/

/-- **Switching on, past side.** Let `U` be a packing union of `c` and `c'` a sub-curriculum
whose lessons avoid `U`. Every packing union `x` of `c'` stays a packing union of `c` when `U`
is added. -/
theorem union_mem_arrowA_of_residual {c c' : List (Finset α)} {U x : Finset α} (hc' : c' <+~ c)
    (hdis : ∀ M ∈ c', Disjoint M U) (hU : U ∈ arrowA c) (hx : x ∈ arrowA c') :
    x ∪ U ∈ arrowA c :=
  union_mem_arrowA (arrowA_mono hc' hx) hU (disjoint_of_mem_arrowA hdis hx)

/-- The complement identity behind the future side: if `U`, `V` are disjoint and `x` avoids
`V`, the complement of `x ∪ U` is the complement of `x` inside `univ \ (U ∪ V)`, together
with `V`. -/
theorem compl_union_eq [Fintype α] {U V x : Finset α} (hUV : Disjoint U V)
    (hxV : Disjoint x V) : univ \ (x ∪ U) = (univ \ (U ∪ V)) \ x ∪ V := by
  ext p
  have hU := fun h : p ∈ U => Finset.disjoint_left.1 hUV h
  have hx := fun h : p ∈ x => Finset.disjoint_left.1 hxV h
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and]
  tauto

/-- **Switching, future side.** Let `U`, `V` be disjoint, `V` a packing union of `c` (the
lessons switched off), `x` disjoint from `V` and `c'` a sub-curriculum. If the complement of `x`
inside `univ \ (U ∪ V)` is a packing union of `c'`, then `x ∪ U ∈ arrowB c`: its complement is
that packing union together with `V`. -/
theorem union_mem_arrowB_of_residual [Fintype α] {c c' : List (Finset α)} {U V x : Finset α}
    (hc' : c' <+~ c) (hV : V ∈ arrowA c) (hUV : Disjoint U V) (hxV : Disjoint x V)
    (hx : (univ \ (U ∪ V)) \ x ∈ arrowA c') : x ∪ U ∈ arrowB c := by
  show univ \ (x ∪ U) ∈ arrowA c
  rw [compl_union_eq hUV hxV]
  exact union_mem_arrowA (arrowA_mono hc' hx) hV
    ((Finset.sdiff_disjoint.mono_left Finset.sdiff_subset).mono_right Finset.subset_union_right)

/-! ## One lesson -/

/-- The residual curriculum of a set of ports `B`: the lessons of `c` disjoint from `B`. -/
def residual (c : List (Finset α)) (B : Finset α) : List (Finset α) :=
  c.filter (fun M => Disjoint M B)

theorem residual_subperm (c : List (Finset α)) (B : Finset α) : residual c B <+~ c :=
  List.filter_sublist.subperm

theorem disjoint_of_mem_residual {c : List (Finset α)} {B M : Finset α}
    (hM : M ∈ residual c B) : Disjoint M B :=
  decide_eq_true_iff.1 (List.mem_filter.1 hM).2

/-- **1. The past case.** A packing union `x` of the residual curriculum of a lesson `L ∈ c` is
disjoint from `L`, and both `x` and `x ∪ L` are packing unions of `c`. -/
theorem past_case {c : List (Finset α)} {L x : Finset α} (hL : L ∈ c)
    (hx : x ∈ arrowA (residual c L)) :
    Disjoint x L ∧ x ∈ arrowA c ∧ x ∪ L ∈ arrowA c :=
  ⟨disjoint_of_mem_arrowA (fun _ => disjoint_of_mem_residual) hx,
    arrowA_mono (residual_subperm c L) hx,
    union_mem_arrowA_of_residual (residual_subperm c L) (fun _ => disjoint_of_mem_residual)
      (mem_arrowA_of_mem hL) hx⟩

/-- State "`L` off": for `x` disjoint from `L`, the complement of `x` is its complement inside
`univ \ L`, together with `L`. -/
theorem compl_off [Fintype α] {L x : Finset α} (hxL : Disjoint x L) :
    univ \ x = (univ \ L) \ x ∪ L := by
  ext p
  have hx := fun h : p ∈ x => Finset.disjoint_left.1 hxL h
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and]
  tauto

/-- State "`L` on": the complement of `x ∪ L` is the complement of `x` inside `univ \ L`. -/
theorem compl_on [Fintype α] (L x : Finset α) : univ \ (x ∪ L) = (univ \ L) \ x := by
  ext p
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and]
  tauto

/-- **2. The future case.** Let `L ∈ c` and `x` disjoint from `L`. If the complement of `x`
inside `univ \ L` is a packing union of the residual curriculum, then `x ∈ arrowB c` and
`x ∪ L ∈ arrowB c`: by `compl_off`, `univ \ x` is that packing union together with the lesson
`L`, which is disjoint from it; by `compl_on`, `univ \ (x ∪ L)` is that packing union. -/
theorem future_case [Fintype α] {c : List (Finset α)} {L x : Finset α} (hL : L ∈ c)
    (hxL : Disjoint x L) (hx : (univ \ L) \ x ∈ arrowA (residual c L)) :
    x ∈ arrowB c ∧ x ∪ L ∈ arrowB c := by
  constructor
  · show univ \ x ∈ arrowA c
    rw [compl_off hxL]
    exact union_mem_arrowA (arrowA_mono (residual_subperm c L) hx) (mem_arrowA_of_mem hL)
      (Finset.sdiff_disjoint.mono_left Finset.sdiff_subset)
  · show univ \ (x ∪ L) ∈ arrowA c
    rw [compl_on]
    exact arrowA_mono (residual_subperm c L) hx

/-! ## Separators -/

/-- A separator of the arrow-of-time pair, orientation "lived past = in `S`": it contains every
packing union and no complement of one. -/
def IsSeparator [Fintype α] (c : List (Finset α)) (S : Set (Finset α)) : Prop :=
  arrowA c ⊆ S ∧ S ∩ arrowB c = ∅

/-- A Boolean separator: `true` on `arrowA c`, `false` on `arrowB c`. -/
def IsBoolSeparator [Fintype α] (c : List (Finset α)) (D : Finset α → Bool) : Prop :=
  (∀ w ∈ arrowA c, D w = true) ∧ ∀ w ∈ arrowB c, D w = false

theorem IsSeparator.not_mem_arrowB [Fintype α] {c : List (Finset α)} {S : Set (Finset α)}
    (hS : IsSeparator c S) {w : Finset α} (hw : w ∈ arrowB c) : w ∉ S := fun h =>
  Set.eq_empty_iff_forall_notMem.1 hS.2 w ⟨h, hw⟩

/-- A Boolean separator gives the separator `{w | D w = true}`. -/
theorem IsBoolSeparator.isSeparator [Fintype α] {c : List (Finset α)} {D : Finset α → Bool}
    (hD : IsBoolSeparator c D) : IsSeparator c {w | D w = true} := by
  refine ⟨fun w hw => hD.1 w hw, Set.eq_empty_iff_forall_notMem.2 fun w ⟨h, hw⟩ => ?_⟩
  have h' : D w = true := h
  rw [hD.2 w hw] at h'
  exact Bool.false_ne_true h'

/-- **3. The separator corollary.** Let `S` be a separator, `L ∈ c` and `x` disjoint from `L`,
with `x` a packing union of the residual curriculum or with its complement inside `univ \ L`
one. Then switching `L` on does not change the value of the separator. -/
theorem separator_switch [Fintype α] {c : List (Finset α)} {S : Set (Finset α)}
    {L x : Finset α} (hS : IsSeparator c S) (hL : L ∈ c) (hxL : Disjoint x L)
    (hx : x ∈ arrowA (residual c L) ∨ (univ \ L) \ x ∈ arrowA (residual c L)) :
    x ∈ S ↔ x ∪ L ∈ S := by
  rcases hx with hx | hx
  · obtain ⟨-, h1, h2⟩ := past_case hL hx
    exact iff_of_true (hS.1 h1) (hS.1 h2)
  · obtain ⟨h1, h2⟩ := future_case hL hxL hx
    exact iff_of_false (hS.not_mem_arrowB h1) (hS.not_mem_arrowB h2)

/-- **3, Boolean form.** -/
theorem IsBoolSeparator.switch [Fintype α] {c : List (Finset α)} {D : Finset α → Bool}
    {L x : Finset α} (hD : IsBoolSeparator c D) (hL : L ∈ c) (hxL : Disjoint x L)
    (hx : x ∈ arrowA (residual c L) ∨ (univ \ L) \ x ∈ arrowA (residual c L)) :
    D (x ∪ L) = D x :=
  Bool.eq_iff_iff.2 (separator_switch hD.isSeparator hL hxL hx).symm

/-- **3, restriction form.** Fix `L ∈ c`. Both restrictions of a separator `S` to the states that
agree on `L`, `y ↦ [y ∈ S]` ("`L` off") and `y ↦ [y ∪ L ∈ S]` ("`L` on"), separate the
arrow-of-time pair of the residual curriculum on the ports `univ \ L`: they are true on its
packing unions and false on the states `y ⊆ univ \ L` whose complement `(univ \ L) \ y` is one
of its packing unions. -/
theorem restrict_separates [Fintype α] {c : List (Finset α)} {S : Set (Finset α)}
    {L : Finset α} (hS : IsSeparator c S) (hL : L ∈ c) :
    (∀ y ∈ arrowA (residual c L), y ∈ S ∧ y ∪ L ∈ S) ∧
      ∀ y, Disjoint y L → (univ \ L) \ y ∈ arrowA (residual c L) → y ∉ S ∧ y ∪ L ∉ S := by
  refine ⟨fun y hy => ?_, fun y hyL hy => ?_⟩
  · obtain ⟨-, h1, h2⟩ := past_case hL hy
    exact ⟨hS.1 h1, hS.1 h2⟩
  · obtain ⟨h1, h2⟩ := future_case hL hyL hy
    exact ⟨hS.not_mem_arrowB h1, hS.not_mem_arrowB h2⟩

/-! ## Several lessons -/

/-- A sub-family `T` of a pairwise disjoint family `F` of lessons splits the union of `F` into
two disjoint packing unions: the lessons of `T` (switched on) and those of `F \ T` (switched
off). -/
theorem family_split {c : List (Finset α)} {F T : Finset (Finset α)} (hF : ∀ L ∈ F, L ∈ c)
    (hpd : (F : Set (Finset α)).PairwiseDisjoint id) (hT : T ⊆ F) :
    T.biUnion id ∈ arrowA c ∧ (F \ T).biUnion id ∈ arrowA c ∧
      Disjoint (T.biUnion id) ((F \ T).biUnion id) ∧
      T.biUnion id ∪ (F \ T).biUnion id = F.biUnion id := by
  refine ⟨biUnion_mem_arrowA (fun L hL => hF L (hT hL)) (hpd.subset (Finset.coe_subset.2 hT)),
    biUnion_mem_arrowA (fun L hL => hF L (Finset.sdiff_subset hL))
      (hpd.subset (Finset.coe_subset.2 Finset.sdiff_subset)), ?_, ?_⟩
  · rw [Finset.disjoint_biUnion_left]
    intro L hL
    rw [Finset.disjoint_biUnion_right]
    intro M hM
    exact hpd (Finset.mem_coe.2 (hT hL)) (Finset.mem_coe.2 (Finset.mem_sdiff.1 hM).1)
      (fun h => (Finset.mem_sdiff.1 hM).2 (h ▸ hL))
  · rw [← Finset.union_biUnion, Finset.union_sdiff_of_subset hT]

/-- **4. The r-lesson version.** Let `F` be a finite family of pairwise disjoint lessons of `c`,
with union `U = F.biUnion id`, and let the residual curriculum be the lessons disjoint from all
of them. For `x` disjoint from `U` that is a residual packing union, or whose complement inside
`univ \ U` is one, and for every sub-family `T ⊆ F`, `x ∪ T.biUnion id ∈ S ↔ x ∈ S`: the value of
the separator does not depend on how the lessons of `F` are split between past and future. -/
theorem separator_family [Fintype α] {c : List (Finset α)} {S : Set (Finset α)}
    {F T : Finset (Finset α)} {x : Finset α} (hS : IsSeparator c S) (hF : ∀ L ∈ F, L ∈ c)
    (hpd : (F : Set (Finset α)).PairwiseDisjoint id) (hxF : Disjoint x (F.biUnion id))
    (hx : x ∈ arrowA (c.filter fun M => ∀ L ∈ F, Disjoint M L) ∨
      (univ \ F.biUnion id) \ x ∈ arrowA (c.filter fun M => ∀ L ∈ F, Disjoint M L))
    (hT : T ⊆ F) : x ∪ T.biUnion id ∈ S ↔ x ∈ S := by
  have hc' : (c.filter fun M => ∀ L ∈ F, Disjoint M L) <+~ c := List.filter_sublist.subperm
  have hdis : ∀ M ∈ c.filter (fun M => ∀ L ∈ F, Disjoint M L), Disjoint M (F.biUnion id) :=
    fun M hM => (Finset.disjoint_biUnion_right _ _ _).2
      (decide_eq_true_iff.1 (List.mem_filter.1 hM).2)
  -- The value of the separator on `x ∪ T'.biUnion id`, for every sub-family `T'`.
  have key : ∀ T' ⊆ F,
      (x ∈ arrowA (c.filter fun M => ∀ L ∈ F, Disjoint M L) → x ∪ T'.biUnion id ∈ S) ∧
      ((univ \ F.biUnion id) \ x ∈ arrowA (c.filter fun M => ∀ L ∈ F, Disjoint M L) →
        x ∪ T'.biUnion id ∉ S) := by
    intro T' hT'
    obtain ⟨hU, hV, hUV, hUVF⟩ := family_split hF hpd hT'
    have hUF : T'.biUnion id ⊆ F.biUnion id :=
      Finset.biUnion_subset_biUnion_of_subset_left id hT'
    have hVF : (F \ T').biUnion id ⊆ F.biUnion id :=
      Finset.biUnion_subset_biUnion_of_subset_left id Finset.sdiff_subset
    refine ⟨fun hx => hS.1 (union_mem_arrowA_of_residual hc'
      (fun M hM => (hdis M hM).mono_right hUF) hU hx), fun hx => hS.not_mem_arrowB
        (union_mem_arrowB_of_residual hc' hV hUV (hxF.mono_right hVF) ?_)⟩
    rw [hUVF]
    exact hx
  have h0 : x ∪ (∅ : Finset (Finset α)).biUnion id = x := by
    rw [Finset.biUnion_empty, Finset.union_empty]
  rcases hx with hx | hx
  · exact iff_of_true ((key T hT).1 hx) (h0 ▸ (key ∅ (Finset.empty_subset F)).1 hx)
  · exact iff_of_false ((key T hT).2 hx) (h0 ▸ (key ∅ (Finset.empty_subset F)).2 hx)

/-- **4, Boolean form.** -/
theorem IsBoolSeparator.family [Fintype α] {c : List (Finset α)} {D : Finset α → Bool}
    {F T : Finset (Finset α)} {x : Finset α} (hD : IsBoolSeparator c D) (hF : ∀ L ∈ F, L ∈ c)
    (hpd : (F : Set (Finset α)).PairwiseDisjoint id) (hxF : Disjoint x (F.biUnion id))
    (hx : x ∈ arrowA (c.filter fun M => ∀ L ∈ F, Disjoint M L) ∨
      (univ \ F.biUnion id) \ x ∈ arrowA (c.filter fun M => ∀ L ∈ F, Disjoint M L))
    (hT : T ⊆ F) : D (x ∪ T.biUnion id) = D x :=
  Bool.eq_iff_iff.2 (separator_family hD.isSeparator hF hpd hxF hx hT)

/-! ## Calibration: the odd cycle -/

/-- The odd cycle on the ports `Fin (2k+1)`: the lessons are the edges `{i, i + 1}` (indices
mod `2k+1`). -/
def cycleCurriculum (k : ℕ) : List (Finset (Fin (2 * k + 1))) :=
  (List.finRange (2 * k + 1)).map fun i => {i, i + 1}

/-- For `k ≥ 1` every edge of the odd cycle has two ports. -/
theorem card_edge {k : ℕ} (hk : 0 < k) (i : Fin (2 * k + 1)) :
    ({i, i + 1} : Finset (Fin (2 * k + 1))).card = 2 := by
  apply Finset.card_pair
  intro h
  have h1 : (0 : Fin (2 * k + 1)) = 1 := add_left_cancel (a := i) (by rw [add_zero]; exact h)
  have h2 := Fin.one_eq_zero_iff.1 h1.symm
  omega

/-- The GF(2) weighting `1` sums to zero on every edge. -/
theorem sum_edge {k : ℕ} (hk : 0 < k) {L : Finset (Fin (2 * k + 1))}
    (hL : L ∈ cycleCurriculum k) : ∑ _p ∈ L, (1 : ZMod 2) = 0 := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hL
  rw [Finset.sum_const, card_edge hk i]
  decide

/-- **5a.** On the odd cycle every packing union has even cardinality. -/
theorem even_card_of_mem_arrowA {k : ℕ} (hk : 0 < k) {w : Finset (Fin (2 * k + 1))}
    (hw : w ∈ arrowA (cycleCurriculum k)) : Even w.card := by
  have h := linear_on_arrowA (a := fun _ => (1 : ZMod 2)) (fun _ hL => sum_edge hk hL) hw
  rw [Finset.sum_const, Nat.smul_one_eq_cast] at h
  exact ZMod.natCast_eq_zero_iff_even.1 h

/-- **5b.** On the odd cycle every element of `arrowB` has odd cardinality. -/
theorem odd_card_of_mem_arrowB {k : ℕ} (hk : 0 < k) {w : Finset (Fin (2 * k + 1))}
    (hw : w ∈ arrowB (cycleCurriculum k)) : Odd w.card := by
  have h := linear_on_arrowB (a := fun _ => (1 : ZMod 2)) (fun _ hL => sum_edge hk hL) hw
  rw [Finset.sum_const, Finset.sum_const, Nat.smul_one_eq_cast, Nat.smul_one_eq_cast,
    Finset.card_univ, Fintype.card_fin, ZMod.natCast_eq_one_iff_odd.2 (odd_two_mul_add_one k)]
    at h
  exact ZMod.natCast_eq_one_iff_odd.1 h

/-- **5c.** On the odd cycle the parity of the state separates the pair, for every `k ≥ 1`. -/
theorem parity_isSeparator {k : ℕ} (hk : 0 < k) :
    IsSeparator (cycleCurriculum k) {w | Even w.card} := by
  refine ⟨fun w hw => even_card_of_mem_arrowA hk hw,
    Set.eq_empty_iff_forall_notMem.2 fun w ⟨h, hw⟩ => ?_⟩
  exact Nat.not_even_iff_odd.2 (odd_card_of_mem_arrowB hk hw) h

/-- **5c, Boolean form.** -/
theorem parity_isBoolSeparator {k : ℕ} (hk : 0 < k) :
    IsBoolSeparator (cycleCurriculum k) fun w => decide (Even w.card) :=
  ⟨fun _ hw => decide_eq_true (even_card_of_mem_arrowA hk hw),
    fun _ hw => decide_eq_false (Nat.not_even_iff_odd.2 (odd_card_of_mem_arrowB hk hw))⟩

/-- The parity separator satisfies the switching identity for every state disjoint from the
edge, with no further hypothesis: adding an edge keeps the parity. -/
theorem parity_switch {k : ℕ} (hk : 0 < k) {L x : Finset (Fin (2 * k + 1))}
    (hL : L ∈ cycleCurriculum k) (hxL : Disjoint x L) :
    Even (x ∪ L).card ↔ Even x.card := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hL
  rw [Finset.card_union_of_disjoint hxL, card_edge hk i, Nat.even_add]
  exact iff_true_right even_two

end LessonSwitch
