import SwitchFree

/-! # Every switch is large in an expanding curriculum

Model of `Plurality.lean` and `SwitchFree.lean` (namespace `M2`): lessons are `Finset α`, a
curriculum is a list of lessons, and a switch `(M₁, M₂)` is two lesson-disjoint packings drawn
from the curriculum with the same union.

`SwitchFree.lean` proves that a curriculum is binding iff it has no switch. Random curricula do
have switches. This file bounds their size: in a curriculum of `k`-port lessons (`k ≥ 3`) that
expands up to `s`, in the sense of `Statement.Expanding` (every family of `1 ≤ r ≤ s` lessons
covers more than `(k − 5/4) r` ports), every switch has more than `s` lessons. Two lived secrets
of one public state are then either the same family or differ in more than `s / 2` lessons on
each side, and every denial of a lived lesson replaces more than `s / 2` lessons of the lived
secret.

Main results
1. `switch_radius`      : a switch `(M₁, M₂)` has `s < |M₁| + |M₂|`.
2. `switch_balanced`    : the two sides of a switch of `k`-port lessons have the same length.
3. `perm_or_far`        : two exact covers of one state are the same family, or each has more
                          than `s / 2` lessons outside the other.
4. `secret_perm_or_far` : the same for two lived secrets of one public state.
5. `denial_far`         : in the counter model of `Deniability.lean` (threshold 1, cap 1, one dose
                          on `w`), a denial of a lesson `T` of a lived secret `P` of `w` is an
                          exact cover of `w` sharing fewer than `|P| − s / 2` lessons with `P`.
-/

namespace M2

open scoped List

variable {α : Type*} [DecidableEq α]

/-- Expansion of a curriculum of `k`-port lessons up to `s`: every sub-family of `1 ≤ r ≤ s`
lessons covers more than `(k − 5/4) r` ports. Same inequality as `Statement.Expanding`. -/
def LessonExpanding (k : ℕ) (c : List (Finset α)) (s : ℕ) : Prop :=
  ∀ X : List (Finset α), X <+~ c → 1 ≤ X.length → X.length ≤ s →
    (4 * k - 5) * X.length < 4 * (bigU X).card

theorem bigU_append (A B : List (Finset α)) : bigU (A ++ B) = bigU A ∪ bigU B := by
  ext x
  simp only [Finset.mem_union, mem_bigU, List.mem_append]
  constructor
  · rintro ⟨L, hL | hL, hx⟩
    · exact Or.inl ⟨L, hL, hx⟩
    · exact Or.inr ⟨L, hL, hx⟩
  · rintro (⟨L, hL, hx⟩ | ⟨L, hL, hx⟩)
    · exact ⟨L, Or.inl hL, hx⟩
    · exact ⟨L, Or.inr hL, hx⟩

/-- A packing of `k`-port lessons covers `k` ports per lesson. -/
theorem card_bigU_packing {k : ℕ} {X : List (Finset α)} (hk : ∀ L ∈ X, L.card = k)
    (hd : X.Pairwise Disjoint) : (bigU X).card = k * X.length := by
  rw [(card_bigU_eq_iff X).2 hd, sum_card_of_card_eq hk]

/-- **A switch is balanced.** The two sides of a switch of `k`-port lessons (`k ≥ 1`) have the
same number of lessons. -/
theorem switch_balanced {k : ℕ} (hk : 1 ≤ k) {c M₁ M₂ : List (Finset α)}
    (hc : ∀ L ∈ c, L.card = k) (hs : Switch c M₁ M₂) : M₁.length = M₂.length := by
  obtain ⟨hsub, -, hd₁, hd₂, hU⟩ := hs
  have h₁ := card_bigU_packing (fun L hL => hc L (hsub.subset (List.mem_append_left _ hL))) hd₁
  have h₂ := card_bigU_packing (fun L hL => hc L (hsub.subset (List.mem_append_right _ hL))) hd₂
  rw [hU, h₂] at h₁
  exact (Nat.eq_of_mul_eq_mul_left hk h₁).symm

/-- **Every switch is large.** In a curriculum of `k`-port lessons (`k ≥ 3`) that expands up to
`s`, every switch has more than `s` lessons. -/
theorem switch_radius {k s : ℕ} (hk : 3 ≤ k) {c M₁ M₂ : List (Finset α)}
    (hc : ∀ L ∈ c, L.card = k) (hexp : LessonExpanding k c s) (hs : Switch c M₁ M₂) :
    s < M₁.length + M₂.length := by
  have hbal := switch_balanced (by omega) hc hs
  obtain ⟨hsub, hne, hd₁, -, hU⟩ := hs
  have h₁ := card_bigU_packing (fun L hL => hc L (hsub.subset (List.mem_append_left _ hL))) hd₁
  have hUX : bigU (M₁ ++ M₂) = bigU M₁ := by rw [bigU_append, ← hU, Finset.union_self]
  have hpos : 0 < M₁.length := List.length_pos_iff.2 hne
  by_contra hle
  have hX := hexp (M₁ ++ M₂) hsub (by rw [List.length_append]; omega)
    (by rw [List.length_append]; omega)
  rw [hUX, h₁, List.length_append, ← hbal] at hX
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  have hsub5 : 4 * (j + 3) - 5 = 4 * j + 7 := by omega
  rw [hsub5] at hX
  have e1 : (4 * j + 7) * (M₁.length + M₁.length) = 8 * (j * M₁.length) + 14 * M₁.length := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
  have e2 : 4 * ((j + 3) * M₁.length) = 4 * (j * M₁.length) + 12 * M₁.length := by
    simp only [Nat.add_mul, Nat.mul_add]; omega
  omega

/-- The argument of `exactCover_perm_of_switchFree`, using only the two candidate switches
built from the lessons on which two exact covers differ. -/
theorem perm_of_no_switch {c P₁ P₂ : List (Finset α)} {w : Finset α} (hnd : c.Nodup)
    (h₁ : ExactCover c w P₁) (h₂ : ExactCover c w P₂)
    (hs₁ : ¬ Switch c (P₁.filter (fun L => L ∉ P₂)) (P₂.filter (fun L => L ∉ P₁)))
    (hs₂ : ¬ Switch c (P₂.filter (fun L => L ∉ P₁)) []) : P₁ ~ P₂ := by
  obtain ⟨hs₁', hd₁, hu₁⟩ := h₁
  obtain ⟨hs₂', hd₂, hu₂⟩ := h₂
  have hn₁ := nodup_of_subperm hs₁' hnd
  have hn₂ := nodup_of_subperm hs₂' hnd
  have hu : bigU P₁ = bigU P₂ := hu₁.trans hu₂.symm
  have hU : bigU (P₁.filter (fun L => L ∉ P₂)) = bigU (P₂.filter (fun L => L ∉ P₁)) :=
    Finset.Subset.antisymm (bigU_filter_subset hd₁ hu) (bigU_filter_subset hd₂ hu.symm)
  have hdM₁ := hd₁.sublist (List.filter_sublist (p := fun L => decide (L ∉ P₂)))
  have hdM₂ := hd₂.sublist (List.filter_sublist (p := fun L => decide (L ∉ P₁)))
  have hsM₂ : P₂.filter (fun L => L ∉ P₁) <+~ c := List.filter_sublist.subperm.trans hs₂'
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
    · refine absurd ⟨?_, hM₂, hdM₂, List.Pairwise.nil, ?_⟩ hs₂
      · rw [List.append_nil]; exact hsM₂
      · rw [← hU, hM₁]
  · refine absurd ⟨?_, hM₁, hdM₁, hdM₂, hU⟩ hs₁
    refine List.Nodup.subperm (List.nodup_append.2 ⟨hn₁.filter _, hn₂.filter _, ?_⟩) ?_
    · intro a ha b hb hab
      rw [hab] at ha
      exact (decide_eq_true_iff.1 (List.mem_filter.1 ha).2) (List.mem_filter.1 hb).1
    · intro L hL
      rcases List.mem_append.1 hL with hL | hL
      · exact hs₁'.subset (List.mem_filter.1 hL).1
      · exact hs₂'.subset (List.mem_filter.1 hL).1

/-- Two exact covers of one state are the same family, or they differ by a switch. -/
theorem perm_or_switch {c P₁ P₂ : List (Finset α)} {w : Finset α} (hnd : c.Nodup)
    (h₁ : ExactCover c w P₁) (h₂ : ExactCover c w P₂) :
    P₁ ~ P₂ ∨ Switch c (P₁.filter (fun L => L ∉ P₂)) (P₂.filter (fun L => L ∉ P₁)) ∨
      Switch c (P₂.filter (fun L => L ∉ P₁)) [] := by
  by_cases hs₁ : Switch c (P₁.filter (fun L => L ∉ P₂)) (P₂.filter (fun L => L ∉ P₁))
  · exact Or.inr (Or.inl hs₁)
  by_cases hs₂ : Switch c (P₂.filter (fun L => L ∉ P₁)) []
  · exact Or.inr (Or.inr hs₂)
  exact Or.inl (perm_of_no_switch hnd h₁ h₂ hs₁ hs₂)

/-- **Two exact covers are equal or far apart.** In a curriculum of distinct `k`-port lessons
(`k ≥ 3`) that expands up to `s`, two exact covers of one state are the same family, or each has
more than `s / 2` lessons outside the other. -/
theorem perm_or_far {k s : ℕ} (hk : 3 ≤ k) {c P₁ P₂ : List (Finset α)} {w : Finset α}
    (hnd : c.Nodup) (hc : ∀ L ∈ c, L.card = k) (hexp : LessonExpanding k c s)
    (h₁ : ExactCover c w P₁) (h₂ : ExactCover c w P₂) :
    P₁ ~ P₂ ∨ (s < 2 * (P₁.filter (fun L => L ∉ P₂)).length ∧
      s < 2 * (P₂.filter (fun L => L ∉ P₁)).length) := by
  rcases perm_or_switch hnd h₁ h₂ with hp | hs | hs
  · exact Or.inl hp
  · have hr := switch_radius hk hc hexp hs
    have hb := switch_balanced (by omega) hc hs
    exact Or.inr ⟨by omega, by omega⟩
  · have hr := switch_radius hk hc hexp hs
    have hb := switch_balanced (by omega) hc hs
    simp only [List.length_nil] at hr hb
    omega

/-- **Two lived secrets are equal or far apart.** Same statement for two lived secrets of one
public state. -/
theorem secret_perm_or_far {k s : ℕ} (hk : 3 ≤ k) {c P₁ P₂ : List (Finset α)} {w : Finset α}
    (hnd : c.Nodup) (hc : ∀ L ∈ c, L.card = k) (hexp : LessonExpanding k c s)
    (h₁ : ValidSecret c w P₁) (h₂ : ValidSecret c w P₂) :
    P₁ ~ P₂ ∨ (s < 2 * (P₁.filter (fun L => L ∉ P₂)).length ∧
      s < 2 * (P₂.filter (fun L => L ∉ P₁)).length) :=
  perm_or_far hk hnd hc hexp (secret_is_cover h₁) (secret_is_cover h₂)

/-- **Every denial is far.** In a curriculum of distinct `k`-port lessons (`k ≥ 3`) that expands
up to `s`, let `T` be a lesson of a lived secret `P` of `w`. If `T` is deniable at "one dose on
`w`" (counter model of `Deniability.lean`, threshold 1, cap 1), the denial is an exact cover `Q`
of `w` without `T`, and more than `s / 2` lessons of `P` are not in `Q`. -/
theorem denial_far {k s : ℕ} (hk : 3 ≤ k) {c P : List (Finset α)} {w T : Finset α}
    (hnd : c.Nodup) (hc : ∀ L ∈ c, L.card = k) (hexp : LessonExpanding k c s)
    (hP : ValidSecret c w P) (hT : T ∈ P)
    (hden : D1.Deniable 1 1 (c : Multiset (Finset α)) (D1.ind w) T) :
    ∃ Q, ExactCover c w Q ∧ T ∉ Q ∧ s < 2 * (P.filter (fun L => L ∉ Q)).length := by
  obtain ⟨Q, hQ, hTQ⟩ := exactCover_of_deniable hnd hden
  refine ⟨Q, hQ, hTQ, ?_⟩
  rcases perm_or_far hk hnd hc hexp (secret_is_cover hP) hQ with hp | ⟨h, -⟩
  · exact absurd (hp.subset hT) hTQ
  · exact h

end M2
