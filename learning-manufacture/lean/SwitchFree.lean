import Plurality
import Deniability

/-! # Verifiable deletion, binding presence: the lived past is unique iff there is no switch

Model of `Plurality.lean`: lessons are `Finset α`, a curriculum is a list of lessons, and the
greedy t = 1 law keeps a lesson iff it is disjoint from the union kept so far. A valid secret of
a public state `w` is the kept family of some lived order of the curriculum ending in `w`
(`ValidSecret`).

A **switch** is a pair of lesson-disjoint packings `M₁ ≠ []` and `M₂`, drawn from the
curriculum as one sub-multiset `M₁ ++ M₂`, with the same union. A curriculum is **binding** when
every public state has at most one lived secret, up to order.

Main results
1. `switch_collision`      : a switch in a curriculum of distinct nonempty lessons gives two
                             lived orders with the same public state and different secrets.
2. `exactCover_perm_of_switchFree`, `binding_of_switchFree` : without a switch, two exact covers
                             of the same state are the same family; hence the curriculum is binding.
3. `binding_iff_switchFree` : for distinct nonempty lessons, binding ⇔ switch-free.
                             `switch_example`: the curriculum of `plurality_example` has a
                             switch, so it is not binding.
4. `mem_of_binding`        : presence is binding: a lesson of one lived secret is in every lived
                             secret of the same state.
5. `mem_of_degree_one`     : a local receipt of presence, with no uniqueness hypothesis: if a port
                             of `w` lies in exactly one curriculum lesson inside `w`, that lesson is
                             in every lived secret of `w`.
6. `not_mem_of_port`       : absence by a zero port: a lesson with a port outside `w` is in no
                             lived secret of `w`.

Bridges
* `exactCover_of_deniable` : in the counter model of `Deniability.lean` (t = 1, C = 1, state =
  one dose on `w`), a denial of `T` is an exact cover of `w` that avoids `T`.
* `not_deniable_of_switchFree` : in a switch-free curriculum of distinct lessons, a lesson of a
  lived secret is not deniable. `not_deniable_of_degree_one`: a lesson with a degree-one port
  inside `w` is not deniable, in any curriculum of distinct lessons.
* `card_le_of_cover`, `card_eq_iff_exactCover` : for 3-port lessons, a family of lessons inside
  `w` that covers `w` has at least `|w| / 3` lessons, with equality iff it is an exact cover.
-/

namespace M2

open scoped List

variable {α : Type*} [DecidableEq α]

/-! ## Switches and binding -/

/-- A switch: two lesson-disjoint packings drawn from the curriculum, the first nonempty, with
the same union. -/
def Switch (c M₁ M₂ : List (Finset α)) : Prop :=
  M₁ ++ M₂ <+~ c ∧ M₁ ≠ [] ∧ M₁.Pairwise Disjoint ∧ M₂.Pairwise Disjoint ∧ bigU M₁ = bigU M₂

/-- The curriculum has no switch. -/
def SwitchFree (c : List (Finset α)) : Prop := ∀ M₁ M₂, ¬ Switch c M₁ M₂

/-- Every public state has at most one lived secret, up to order. -/
def Binding (c : List (Finset α)) : Prop :=
  ∀ w P₁ P₂, ValidSecret c w P₁ → ValidSecret c w P₂ → P₁ ~ P₂

omit [DecidableEq α] in
/-- A sub-multiset of a curriculum of distinct lessons has distinct lessons. -/
theorem nodup_of_subperm {l₁ l₂ : List (Finset α)} (h : l₁ <+~ l₂) (hnd : l₂.Nodup) :
    l₁.Nodup := by
  obtain ⟨l, hp, hs⟩ := h
  exact hp.nodup_iff.1 (hnd.sublist hs)

omit [DecidableEq α] in
/-- In a packing, two lessons that share a port are the same lesson. -/
theorem eq_of_mem_of_mem {P : List (Finset α)} (hP : P.Pairwise Disjoint) {L L' : Finset α}
    (hL : L ∈ P) (hL' : L' ∈ P) {x : α} (hx : x ∈ L) (hx' : x ∈ L') : L = L' := by
  by_contra hne
  exact Finset.disjoint_left.1 (hP.forall hL hL' hne) hx hx'

/-! ## A switch is a collision -/

/-- Living a packing `A`, then lessons `B` that are nonempty and inside `bigU A`, then `r`: the
learner keeps `A`, blocks all of `B`, and continues on `r` from the state `bigU A`. -/
theorem kept_packing_blocked_append {A B r : List (Finset α)} (hA : A.Pairwise Disjoint)
    (hB : ∀ L ∈ B, L.Nonempty ∧ L ⊆ bigU A) :
    kept ∅ (A ++ (B ++ r)) = A ++ kept (bigU A) r ∧ W (A ++ (B ++ r)) = final (bigU A) r := by
  obtain ⟨hkA, hfA⟩ := kept_of_packing ∅ A hA (fun L _ => Finset.disjoint_empty_right L)
  rw [Finset.empty_union] at hfA
  have hblk : ∀ L ∈ B, ¬ Disjoint L (bigU A) := by
    intro L hL hd
    obtain ⟨⟨x, hx⟩, hsub⟩ := hB L hL
    exact Finset.disjoint_left.1 hd hx (hsub hx)
  obtain ⟨hkB, hfB⟩ := kept_of_blocked _ B hblk
  obtain ⟨h1, h2⟩ := kept_append ∅ A (B ++ r)
  obtain ⟨h3, h4⟩ := kept_append (bigU A) B r
  refine ⟨?_, ?_⟩
  · rw [h1, hkA, hfA, h3, hkB, hfB, List.nil_append]
  · rw [W, h2, hfA, h4, hfB]

/-- **A switch is a collision.** In a curriculum of distinct nonempty lessons, a switch
`(M₁, M₂)` gives two lived orders, `M₁ ++ M₂ ++ r` and `M₂ ++ M₁ ++ r` (`r` the rest), with the
same public state and the lived secrets `M₁ ++ G` and `M₂ ++ G` (`G` the lessons kept from `r`),
which are not the same family. -/
theorem switch_collision {c M₁ M₂ : List (Finset α)} (hne : ∀ L ∈ c, L.Nonempty)
    (hnd : c.Nodup) (hs : Switch c M₁ M₂) :
    ∃ w P₁ P₂, ValidSecret c w P₁ ∧ ValidSecret c w P₂ ∧ ¬ P₁ ~ P₂ := by
  obtain ⟨hsub, hM₁, hd₁, hd₂, hU⟩ := hs
  have hnd' : (M₁ ++ M₂).Nodup := nodup_of_subperm hsub hnd
  obtain ⟨l, hlM, hlc⟩ := hsub
  obtain ⟨r, hr⟩ := hlc.exists_perm_append
  have hc : M₁ ++ M₂ ++ r ~ c := (hlM.append_right r).symm.trans hr.symm
  have hc₁ : M₁ ++ (M₂ ++ r) ~ c := by rw [← List.append_assoc]; exact hc
  have hc₂ : M₂ ++ (M₁ ++ r) ~ c := by
    rw [← List.append_assoc]; exact (List.perm_append_comm.append_right r).trans hc
  have hmem : ∀ L ∈ M₁ ++ M₂, L.Nonempty := fun L hL =>
    hne L (hc.subset (List.mem_append_left _ hL))
  have hB₁ : ∀ L ∈ M₂, L.Nonempty ∧ L ⊆ bigU M₁ := fun L hL =>
    ⟨hmem L (List.mem_append_right _ hL), by
      rw [hU]; exact fun x hx => mem_bigU.2 ⟨L, hL, hx⟩⟩
  have hB₂ : ∀ L ∈ M₁, L.Nonempty ∧ L ⊆ bigU M₂ := fun L hL =>
    ⟨hmem L (List.mem_append_left _ hL), by
      rw [← hU]; exact fun x hx => mem_bigU.2 ⟨L, hL, hx⟩⟩
  obtain ⟨hk₁, hw₁⟩ := kept_packing_blocked_append (r := r) hd₁ hB₁
  obtain ⟨hk₂, hw₂⟩ := kept_packing_blocked_append (r := r) hd₂ hB₂
  rw [← hU] at hk₂ hw₂
  refine ⟨final (bigU M₁) r, M₁ ++ kept (bigU M₁) r, M₂ ++ kept (bigU M₁) r,
    ⟨_, hc₁, hk₁, hw₁⟩, ⟨_, hc₂, hk₂, hw₂⟩, fun hp => ?_⟩
  obtain ⟨L, hL⟩ := List.exists_mem_of_ne_nil M₁ hM₁
  exact List.disjoint_of_nodup_append hnd' hL (((List.perm_append_right_iff _).1 hp).subset hL)

/-! ## No switch, no collision -/

/-- Two exact covers of the same state: the ports of the lessons of `P₁` outside `P₂` are
covered by the lessons of `P₂` outside `P₁`. -/
theorem bigU_filter_subset {P₁ P₂ : List (Finset α)}
    (hd₁ : P₁.Pairwise Disjoint) (hu : bigU P₁ = bigU P₂) :
    bigU (P₁.filter (fun L => L ∉ P₂)) ⊆ bigU (P₂.filter (fun L => L ∉ P₁)) := by
  intro x hx
  obtain ⟨L, hL, hxL⟩ := mem_bigU.1 hx
  obtain ⟨hL₁, hL₂⟩ := List.mem_filter.1 hL
  have hx₂ : x ∈ bigU P₂ := by rw [← hu]; exact mem_bigU.2 ⟨L, hL₁, hxL⟩
  obtain ⟨L', hL', hxL'⟩ := mem_bigU.1 hx₂
  refine mem_bigU.2 ⟨L', List.mem_filter.2 ⟨hL', ?_⟩, hxL'⟩
  rw [decide_eq_true_eq]
  intro hL'₁
  rw [eq_of_mem_of_mem hd₁ hL₁ hL'₁ hxL hxL', decide_eq_true_eq] at hL₂
  exact hL₂ hL'

/-- **Exact covers are unique without a switch.** In a switch-free curriculum of distinct
lessons, two exact covers of the same state are the same family. (No nonemptiness hypothesis:
an empty curriculum lesson is itself a switch `([∅], [])`.) -/
theorem exactCover_perm_of_switchFree {c P₁ P₂ : List (Finset α)} {w : Finset α}
    (hnd : c.Nodup) (hsf : SwitchFree c) (h₁ : ExactCover c w P₁) (h₂ : ExactCover c w P₂) :
    P₁ ~ P₂ := by
  obtain ⟨hs₁, hd₁, hu₁⟩ := h₁
  obtain ⟨hs₂, hd₂, hu₂⟩ := h₂
  have hn₁ := nodup_of_subperm hs₁ hnd
  have hn₂ := nodup_of_subperm hs₂ hnd
  have hu : bigU P₁ = bigU P₂ := hu₁.trans hu₂.symm
  have hU : bigU (P₁.filter (fun L => L ∉ P₂)) = bigU (P₂.filter (fun L => L ∉ P₁)) :=
    Finset.Subset.antisymm (bigU_filter_subset hd₁ hu) (bigU_filter_subset hd₂ hu.symm)
  have hdM₁ := hd₁.sublist (List.filter_sublist (p := fun L => decide (L ∉ P₂)))
  have hdM₂ := hd₂.sublist (List.filter_sublist (p := fun L => decide (L ∉ P₁)))
  have hsM₂ : P₂.filter (fun L => L ∉ P₁) <+~ c := List.filter_sublist.subperm.trans hs₂
  by_cases hM₁ : P₁.filter (fun L => L ∉ P₂) = []
  · by_cases hM₂ : P₂.filter (fun L => L ∉ P₁) = []
    · rw [List.perm_ext_iff_of_nodup hn₁ hn₂]
      intro L
      constructor
      · intro hL
        by_contra hL'
        have : L ∈ P₁.filter (fun L => L ∉ P₂) := List.mem_filter.2 ⟨hL, decide_eq_true hL'⟩
        rw [hM₁] at this
        exact List.not_mem_nil this
      · intro hL
        by_contra hL'
        have : L ∈ P₂.filter (fun L => L ∉ P₁) := List.mem_filter.2 ⟨hL, decide_eq_true hL'⟩
        rw [hM₂] at this
        exact List.not_mem_nil this
    · refine absurd ⟨?_, hM₂, hdM₂, List.Pairwise.nil, ?_⟩ (hsf _ [])
      · rw [List.append_nil]; exact hsM₂
      · rw [← hU, hM₁]
  · refine absurd ⟨?_, hM₁, hdM₁, hdM₂, hU⟩ (hsf _ _)
    refine List.Nodup.subperm (List.nodup_append.2 ⟨hn₁.filter _, hn₂.filter _, ?_⟩) ?_
    · intro a ha b hb hab
      rw [hab] at ha
      exact (decide_eq_true_iff.1 (List.mem_filter.1 ha).2) (List.mem_filter.1 hb).1
    · intro L hL
      rcases List.mem_append.1 hL with hL | hL
      · exact hs₁.subset (List.mem_filter.1 hL).1
      · exact hs₂.subset (List.mem_filter.1 hL).1

/-- **No switch, binding.** A switch-free curriculum of distinct lessons is binding: every public
state has at most one lived secret, up to order. -/
theorem binding_of_switchFree {c : List (Finset α)} (hnd : c.Nodup) (hsf : SwitchFree c) :
    Binding c := fun _ _ _ h₁ h₂ =>
  exactCover_perm_of_switchFree hnd hsf (secret_is_cover h₁) (secret_is_cover h₂)

/-- **Binding iff switch-free.** For a curriculum of distinct nonempty lessons, every public
state has at most one lived secret iff the curriculum has no switch. -/
theorem binding_iff_switchFree {c : List (Finset α)} (hne : ∀ L ∈ c, L.Nonempty)
    (hnd : c.Nodup) : Binding c ↔ SwitchFree c := by
  refine ⟨fun hb M₁ M₂ hs => ?_, binding_of_switchFree hnd⟩
  obtain ⟨w, P₁, P₂, h₁, h₂, hn⟩ := switch_collision hne hnd hs
  exact hn (hb w P₁ P₂ h₁ h₂)

/-- The 4-port curriculum of `plurality_example` has a switch, so it is not binding. -/
theorem switch_example :
    let c : List (Finset (Fin 4)) := [{0, 1}, {2, 3}, {0, 2}, {1, 3}]
    Switch c [{0, 1}, {2, 3}] [{0, 2}, {1, 3}] ∧ ¬ Binding c := by
  intro c
  have hs : Switch c [{0, 1}, {2, 3}] [{0, 2}, {1, 3}] := by
    unfold Switch; decide
  exact ⟨hs, fun hb => (binding_iff_switchFree (by decide) (by decide)).1 hb _ _ hs⟩

/-! ## Presence and absence -/

/-- **Presence is binding.** In a binding curriculum, a lesson of one lived secret of `w` is in
every lived secret of `w`. -/
theorem mem_of_binding {c P₁ P₂ : List (Finset α)} {w T : Finset α} (hb : Binding c)
    (h₁ : ValidSecret c w P₁) (h₂ : ValidSecret c w P₂) (hT : T ∈ P₁) : T ∈ P₂ :=
  (hb w P₁ P₂ h₁ h₂).subset hT

/-- A degree-one port pins its lesson in every exact cover: if `p ∈ w` and `T` is the only
curriculum lesson inside `w` through `p`, every exact cover of `w` contains `T`. -/
theorem mem_of_degree_one_cover {c Q : List (Finset α)} {w T : Finset α} {p : α}
    (hQ : ExactCover c w Q) (hp : p ∈ w) (hdeg : ∀ L ∈ c, L ⊆ w → p ∈ L → L = T) : T ∈ Q := by
  obtain ⟨hsub, -, hcov⟩ := hQ
  rw [← hcov] at hp
  obtain ⟨L, hL, hpL⟩ := mem_bigU.1 hp
  have hLw : L ⊆ w := by rw [← hcov]; exact fun x hx => mem_bigU.2 ⟨L, hL, hx⟩
  rwa [← hdeg L (hsub.subset hL) hLw hpL]

/-- **A degree-one port is a receipt of presence.** If `p ∈ w` and `T` is the only curriculum
lesson inside `w` through `p`, then `T` is in every lived secret of `w`. No uniqueness
hypothesis on the curriculum is needed, nor `T ∈ c`, `T ⊆ w` or `p ∈ T`: some lesson of the
secret covers `p`, and it is a curriculum lesson inside `w`, hence `T`. -/
theorem mem_of_degree_one {c P : List (Finset α)} {w T : Finset α} {p : α}
    (hP : ValidSecret c w P) (hp : p ∈ w) (hdeg : ∀ L ∈ c, L ⊆ w → p ∈ L → L = T) : T ∈ P :=
  mem_of_degree_one_cover (secret_is_cover hP) hp hdeg

/-- **Absence by a zero port.** A lesson with a port outside `w` is in no lived secret of `w`. -/
theorem not_mem_of_port {c P : List (Finset α)} {w T : Finset α} {p : α}
    (hP : ValidSecret c w P) (hpT : p ∈ T) (hpw : p ∉ w) : T ∉ P := by
  intro hT
  obtain ⟨-, -, hcov⟩ := secret_is_cover hP
  exact hpw (hcov ▸ mem_bigU.2 ⟨T, hT, hpT⟩)

/-! ## Bridge to deniability (`Deniability.lean`, t = 1, C = 1) -/

/-- A port has a writer in `S` iff some lesson of `S` contains it. -/
theorem cnt_pos_iff {S : Multiset (Finset α)} {p : α} : 0 < D1.cnt S p ↔ ∃ L ∈ S, p ∈ L := by
  unfold D1.cnt
  rw [Multiset.card_pos_iff_exists_mem]
  simp only [Multiset.mem_filter]

/-- At most one writer per port makes a packing. -/
theorem pairwise_disjoint_of_cnt :
    ∀ l : List (Finset α), (∀ p, D1.cnt (l : Multiset (Finset α)) p ≤ 1) → l.Pairwise Disjoint
  | [], _ => List.Pairwise.nil
  | L :: l, h => by
    have h' : ∀ p, D1.cnt (l : Multiset (Finset α)) p + (if p ∈ L then 1 else 0) ≤ 1 := by
      intro p; rw [← D1.cnt_cons, Multiset.cons_coe]; exact h p
    refine List.pairwise_cons.2 ⟨fun M hM => Finset.disjoint_left.2 fun p hpL hpM => ?_,
      pairwise_disjoint_of_cnt l fun p => ?_⟩
    · have h1 : 0 < D1.cnt (l : Multiset (Finset α)) p :=
        cnt_pos_iff.2 ⟨M, Multiset.mem_coe.2 hM, hpM⟩
      have h2 := h' p
      rw [ite_eq_left hpL] at h2
      omega
    · have h2 := h' p
      omega

/-- A writer set of the counter model whose counts are the indicator of `w` is an exact cover
of `w`. -/
theorem exactCover_of_cnt {c : List (Finset α)} {w : Finset α} {S : Multiset (Finset α)}
    (hSc : S ≤ c) (hg : D1.ind w = D1.cnt S) : ExactCover c w S.toList := by
  refine ⟨Multiset.coe_le.1 (by rw [Multiset.coe_toList]; exact hSc),
    pairwise_disjoint_of_cnt _ fun p => ?_, ?_⟩
  · rw [Multiset.coe_toList, ← hg]; unfold D1.ind; split_ifs <;> omega
  · ext p
    rw [mem_bigU]
    constructor
    · rintro ⟨L, hL, hpL⟩
      have h := cnt_pos_iff.2 ⟨L, Multiset.mem_toList.1 hL, hpL⟩
      rw [← hg] at h
      unfold D1.ind at h
      split_ifs at h with hpw
      · exact hpw
      · omega
    · intro hpw
      have h : 0 < D1.cnt S p := by rw [← hg]; simp [D1.ind, hpw]
      obtain ⟨L, hL, hpL⟩ := cnt_pos_iff.1 h
      exact ⟨L, Multiset.mem_toList.2 hL, hpL⟩

/-- **A denial is an exact cover avoiding the lesson.** In a curriculum of distinct lessons, if
`T` is deniable at the state "one dose on `w`" of the counter model (`D1.Deniable`, threshold 1,
cap 1), then some exact cover of `w` by curriculum lessons avoids `T`. -/
theorem exactCover_of_deniable {c : List (Finset α)} {w T : Finset α} (hnd : c.Nodup)
    (hden : D1.Deniable 1 1 (c : Multiset (Finset α)) (D1.ind w) T) :
    ∃ Q, ExactCover c w Q ∧ T ∉ Q := by
  obtain ⟨S, hL⟩ := hden
  obtain ⟨hSc, -, hg, -, -⟩ := (D1.lived_iff le_rfl _ _ S).1 hL
  refine ⟨S.toList, exactCover_of_cnt (hSc.trans (Multiset.erase_le T _)) hg, fun hT => ?_⟩
  have hTe := Multiset.mem_of_le hSc (Multiset.mem_toList.1 hT)
  rw [(Multiset.coe_nodup.2 hnd).mem_erase_iff] at hTe
  exact hTe.1 rfl

/-- **Lived lessons are undeniable without a switch.** In a switch-free curriculum of distinct
lessons, a lesson `T` of a lived secret of `w` is not deniable at the state "one dose on `w`" of
the counter model (`D1.Deniable`, threshold 1, cap 1): no lived past of the curriculum without
`T` reaches it. -/
theorem not_deniable_of_switchFree {c P : List (Finset α)} {w T : Finset α} (hnd : c.Nodup)
    (hsf : SwitchFree c) (hP : ValidSecret c w P) (hT : T ∈ P) :
    ¬ D1.Deniable 1 1 (c : Multiset (Finset α)) (D1.ind w) T := by
  intro hden
  obtain ⟨Q, hQ, hTQ⟩ := exactCover_of_deniable hnd hden
  exact hTQ ((exactCover_perm_of_switchFree hnd hsf (secret_is_cover hP) hQ).subset hT)

/-- **A degree-one port is a receipt of undeniability.** In a curriculum of distinct lessons, if
`p ∈ w` and `T` is the only curriculum lesson inside `w` through `p`, then `T` is not deniable
at "one dose on `w`" (threshold 1, cap 1). No switch-freeness is needed. -/
theorem not_deniable_of_degree_one {c : List (Finset α)} {w T : Finset α} {p : α}
    (hnd : c.Nodup) (hp : p ∈ w) (hdeg : ∀ L ∈ c, L ⊆ w → p ∈ L → L = T) :
    ¬ D1.Deniable 1 1 (c : Multiset (Finset α)) (D1.ind w) T := by
  intro hden
  obtain ⟨Q, hQ, hTQ⟩ := exactCover_of_deniable hnd hden
  exact hTQ (mem_of_degree_one_cover hQ hp hdeg)

/-! ## Inverting is decoding, for 3-port lessons -/

/-- The union of a family has at most the summed size of its lessons. -/
theorem card_bigU_le : ∀ X : List (Finset α), (bigU X).card ≤ (X.map Finset.card).sum
  | [] => by simp [bigU]
  | L :: X => by
    simp only [bigU, List.map_cons, List.sum_cons]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left (card_bigU_le X) _)

/-- The union has the summed size iff the family is a packing. -/
theorem card_bigU_eq_iff :
    ∀ X : List (Finset α), (bigU X).card = (X.map Finset.card).sum ↔ X.Pairwise Disjoint
  | [] => by simp [bigU]
  | L :: X => by
    simp only [bigU, List.map_cons, List.sum_cons, List.pairwise_cons]
    rw [← card_bigU_eq_iff X]
    have hdis : Disjoint L (bigU X) ↔ ∀ M ∈ X, Disjoint L M := by
      constructor
      · intro h M hM
        exact h.mono_right fun x hx => mem_bigU.2 ⟨M, hM, hx⟩
      · intro h
        rw [Finset.disjoint_left]
        intro x hxL hxU
        obtain ⟨M, hM, hxM⟩ := mem_bigU.1 hxU
        exact Finset.disjoint_left.1 (h M hM) hxL hxM
    rw [← hdis, ← Finset.card_union_eq_card_add_card]
    have h1 := Finset.card_union_le L (bigU X)
    have h2 := card_bigU_le X
    omega

omit [DecidableEq α] in
/-- A family of `k`-port lessons has summed size `k` times its length. -/
theorem sum_card_of_card_eq {k : ℕ} :
    ∀ {X : List (Finset α)}, (∀ L ∈ X, L.card = k) → (X.map Finset.card).sum = k * X.length
  | [], _ => by simp
  | L :: X, h => by
    rw [List.map_cons, List.sum_cons, h L List.mem_cons_self,
      sum_card_of_card_eq fun M hM => h M (List.mem_cons_of_mem _ hM), List.length_cons,
      Nat.mul_add_one, Nat.add_comm]

/-- **Covering needs `|w| / 3` lessons.** A family of 3-port lessons that covers `w` has at
least `|w| / 3` lessons. -/
theorem card_le_of_cover {X : List (Finset α)} {w : Finset α} (h3 : ∀ L ∈ X, L.card = 3)
    (hcov : w ⊆ bigU X) : w.card ≤ 3 * X.length := by
  rw [← sum_card_of_card_eq h3]
  exact (Finset.card_le_card hcov).trans (card_bigU_le X)

/-- **Inverting is decoding.** A family `X` of curriculum lessons with 3 ports each, inside `w`,
that covers `w`, has exactly `|w| / 3` lessons iff it is an exact cover of `w`, i.e. a lived
secret whenever `w` is a genuine public state (`secret_iff_cover`). -/
theorem card_eq_iff_exactCover {c X : List (Finset α)} {w : Finset α} (hXc : X <+~ c)
    (h3 : ∀ L ∈ X, L.card = 3 ∧ L ⊆ w) (hcov : w ⊆ bigU X) :
    w.card = 3 * X.length ↔ ExactCover c w X := by
  have hU : bigU X = w := Finset.Subset.antisymm (fun x hx => by
    obtain ⟨L, hL, hxL⟩ := mem_bigU.1 hx
    exact (h3 L hL).2 hxL) hcov
  rw [← sum_card_of_card_eq fun L hL => (h3 L hL).1, ← hU, card_bigU_eq_iff]
  exact ⟨fun h => ⟨hXc, h, rfl⟩, fun h => h.2.1⟩

end M2
