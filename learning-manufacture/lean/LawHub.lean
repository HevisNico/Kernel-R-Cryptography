import LawCapped

/-! # Cap 1, `k ≥ t + 2`: exact cover through hub padding

At cap `C = 1` a state is a set of ports, and for `t ≥ 2` the order matters: a lesson writes only
while fewer than `t` of its ports are set. Pad every option `O` of an exact-cover instance on `U`
with the same `t - 1` *hub* ports `H`. After the first write all hubs are set, so a later option
writes iff none of its elements is set yet: the writers of a lived history are disjoint outside
the hubs, and the all-ones target on `H ∪ U` is lived iff the options contain an exact cover of
`U`. With options of `ν` elements the lessons have `k = t - 1 + ν` ports; for `ν ≥ 3` this is
exact cover by `ν`-sets, NP-complete, so every cell `C = 1`, `k ≥ t + 2` is NP-complete.

Main result
* `hub_lived_iff_exactCover`.
-/

namespace LawHub

open Finset D1 LawCapped

variable {α : Type*} [DecidableEq α]

/-- An option padded with the hubs. -/
def hubify (H O : Finset α) : Finset α := H ∪ O

/-- The all-ones target on a set of ports. -/
def ones (W : Finset α) : α → ℕ := fun p => if p ∈ W then 1 else 0

theorem cnt_hubify_hub (H : Finset α) (F : Multiset (Finset α)) {p : α} (hp : p ∈ H) :
    cnt (F.map (hubify H)) p = Multiset.card F := by
  unfold cnt
  rw [Multiset.filter_map, Multiset.card_map, Multiset.filter_eq_self.2]
  intro O _; simp [Function.comp, hubify, hp]

theorem cnt_hubify_out (H : Finset α) (F : Multiset (Finset α)) {p : α} (hp : p ∉ H) :
    cnt (F.map (hubify H)) p = cnt F p := by
  unfold cnt
  rw [Multiset.filter_map, Multiset.card_map]
  congr 2
  funext O
  simp [Function.comp, hubify, hp]

/-- The load of a padded option: the hubs plus its own elements. -/
theorem load_hubify (g : α → ℕ) {H O : Finset α} (hd : Disjoint H O) :
    load g (hubify H O) = load g H + load g O := by
  unfold load hubify
  exact Finset.sum_union hd

/-- In a write order of padded options at cap 1, every element is written at most once. -/
theorem cvalid_disjoint {t : ℕ} (H U : Finset α) (ht : H.card + 1 = t) (hHU : Disjoint H U) :
    ∀ (A : Multiset (Finset α)) (l : List (Finset α)), CValidOrder t 1 A l →
      (∀ T ∈ A, H ⊆ T) → (∀ T ∈ l, ∃ O ⊆ U, T = hubify H O) → (∀ x ∈ U, cnt A x ≤ 1) →
      ∀ x ∈ U, cnt (A + (l : Multiset (Finset α))) x ≤ 1
  | A, [], _, _, _, hA => by simpa using hA
  | A, T :: l, ⟨hP, hl⟩, hAH, hlT, hA => by
    obtain ⟨O, hOU, rfl⟩ := hlT T (List.mem_cons_self ..)
    have hdis : Disjoint H O := Finset.disjoint_of_subset_right hOU hHU
    have hstep : ∀ x ∈ U, cnt (hubify H O ::ₘ A) x ≤ 1 := by
      intro x hx
      rw [cnt_cons]
      by_cases hxO : x ∈ hubify H O
      · rw [ite_eq_left hxO]
        rcases Multiset.empty_or_exists_mem A with h0 | ⟨T', hT'⟩
        · subst h0; simp [cnt_zero]
        · -- all hubs are set, so the elements of `O` must be free
          have hH : load (capCnt 1 A) H = H.card := by
            unfold load
            rw [Finset.card_eq_sum_ones]
            refine Finset.sum_congr rfl fun p hp => ?_
            have : 1 ≤ cnt A p := by
              unfold cnt
              exact Multiset.card_pos_iff_exists_mem.2
                ⟨T', Multiset.mem_filter.2 ⟨hT', hAH T' hT' hp⟩⟩
            simp only [capCnt]; omega
          have h1 := hP.1
          rw [load_hubify _ hdis, hH] at h1
          have hxO' : x ∈ O := by
            rcases Finset.mem_union.1 hxO with h | h
            · exact absurd hx (Finset.disjoint_left.1 hHU h)
            · exact h
          have := D1.le_load (g := capCnt 1 A) hxO'
          have hz : cnt A x = 0 := by
            simp only [capCnt] at this; omega
          omega
      · rw [ite_eq_right hxO]; simpa using hA x hx
    have := cvalid_disjoint H U ht hHU _ l hl
      (fun T hT => by
        rcases Multiset.mem_cons.1 hT with rfl | hT
        · exact Finset.subset_union_left
        · exact hAH T hT)
      (fun T hT => hlT T (List.mem_cons_of_mem _ hT)) hstep
    intro x hx
    have h := this x hx
    rwa [← Multiset.cons_coe, Multiset.add_cons, ← Multiset.cons_add]

/-- **Hub padding.** At cap 1, with `t - 1` hubs `H`, elements `U` (nonempty, disjoint from
`H`) and nonempty options inside `U`, the all-ones target on `H ∪ U` of the padded curriculum
is lived iff some sub-family of the options covers every element exactly once. -/
theorem hub_lived_iff_exactCover {t : ℕ} (H U : Finset α) (ht : H.card + 1 = t)
    (hHU : Disjoint H U) (hU : U.Nonempty) (F : Multiset (Finset α))
    (hF : ∀ O ∈ F, O ⊆ U ∧ O.Nonempty) :
    (∃ S, Lived t 1 (F.map (hubify H)) (ones (H ∪ U)) S) ↔ ∃ F' ≤ F, ∀ x ∈ U, cnt F' x = 1 := by
  have hinj : ∀ O ∈ F, hubify H O \ H = O := by
    intro O hO
    unfold hubify
    rw [Finset.union_sdiff_left, Finset.sdiff_eq_self_iff_disjoint]
    exact (Finset.disjoint_of_subset_right (hF O hO).1 hHU).symm
  have hcntF : ∀ (F' : Multiset (Finset α)), F' ≤ F → ∀ p, p ∉ U → cnt F' p = 0 := by
    intro F' hF' p hp
    have h1 := D1.cnt_mono hF' p
    have h2 : cnt F p = 0 := by
      unfold cnt
      rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
      exact fun O hO hpO => hp ((hF O hO).1 hpO)
    omega
  constructor
  · rintro ⟨S, hL⟩
    obtain ⟨hSc, hg, -, l, hl, hv⟩ := (lived_iff_cap _ _ S).1 hL
    -- the writers are padded options
    set F' := S.map (fun T => T \ H) with hF'
    have hF'F : F' ≤ F := by
      have := Multiset.map_le_map (f := fun T => T \ H) hSc
      have e : Multiset.map ((fun T => T \ H) ∘ hubify H) F = F := by
        conv_rhs => rw [← Multiset.map_id F]
        exact Multiset.map_congr rfl fun O hO => hinj O hO
      rw [Multiset.map_map, e] at this
      exact this
    have hSF : S = F'.map (hubify H) := by
      rw [hF', Multiset.map_map]
      conv_lhs => rw [← Multiset.map_id S]
      refine Multiset.map_congr rfl fun T hT => ?_
      obtain ⟨O, hO, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_le hSc hT)
      simp [Function.comp, hinj O hO]
    refine ⟨F', hF'F, fun x hx => ?_⟩
    have hxH : x ∉ H := fun h => Finset.disjoint_left.1 hHU h hx
    have hge : 1 ≤ cnt F' x := by
      have := congrFun hg x
      simp only [ones, capCnt, Finset.mem_union, hx, or_true, ite_true] at this
      rw [hSF, cnt_hubify_out H F' hxH] at this
      omega
    have hle := cvalid_disjoint H U ht hHU 0 l hv (by simp)
      (fun T hT => by
        have hTS : T ∈ S := by rw [← hl]; exact Multiset.mem_coe.2 hT
        rw [hSF] at hTS
        obtain ⟨O, hO, rfl⟩ := Multiset.mem_map.1 hTS
        exact ⟨O, (hF O (Multiset.mem_of_le hF'F hO)).1, rfl⟩)
      (by simp [cnt_zero]) x hx
    rw [Multiset.zero_add, hl, hSF, cnt_hubify_out H F' hxH] at hle
    omega
  · rintro ⟨F', hF'F, hcov⟩
    obtain ⟨x₀, hx₀⟩ := hU
    have hF'0 : F' ≠ 0 := by
      intro h; have := hcov x₀ hx₀; rw [h, cnt_zero] at this; simp at this
    set S := F'.map (hubify H) with hS
    have hcntS : ∀ x ∈ U, cnt S x = 1 := by
      intro x hx
      rw [hS, cnt_hubify_out H F' (fun h => Finset.disjoint_left.1 hHU h hx), hcov x hx]
    refine ⟨S, (lived_iff_cap _ _ S).2 ⟨Multiset.map_le_map hF'F, ?_, ?_, S.toList,
      Multiset.coe_toList S, ?_⟩⟩
    · funext p
      simp only [ones, capCnt, Finset.mem_union]
      by_cases hpH : p ∈ H
      · rw [ite_eq_left (Or.inl hpH), hS, cnt_hubify_hub H F' hpH]
        have := Multiset.card_pos.2 hF'0
        omega
      · by_cases hpU : p ∈ U
        · rw [ite_eq_left (Or.inr hpU), hcntS p hpU]; rfl
        · rw [ite_eq_right (by tauto), hS, cnt_hubify_out H F' hpH, hcntF F' hF'F p hpU]; rfl
    · intro T hT hP
      have hTc : T ∈ F.map (hubify H) := Multiset.mem_of_le (Multiset.sub_le_self _ _) hT
      obtain ⟨O, hO, rfl⟩ := Multiset.mem_map.1 hTc
      obtain ⟨hOU, hOne⟩ := hF O hO
      have hdis : Disjoint H O := Finset.disjoint_of_subset_right hOU hHU
      have h1 := hP.1
      rw [load_hubify _ hdis] at h1
      have hH : load (ones (H ∪ U)) H = H.card := by
        unfold load; rw [Finset.card_eq_sum_ones]
        exact Finset.sum_congr rfl fun p hp => by simp [ones, hp]
      obtain ⟨x, hx⟩ := hOne
      have := D1.le_load (g := ones (H ∪ U)) hx
      simp only [ones, Finset.mem_union, hOU hx, or_true, ite_true] at this
      omega
    · refine cvalid_of_bound S _ (fun T hT A' hA' => ?_) 0 (by simp)
      have hTS : T ∈ S := Multiset.mem_toList.1 hT
      obtain ⟨O, hO, rfl⟩ := Multiset.mem_map.1 hTS
      obtain ⟨hOU, ⟨x, hx⟩⟩ := hF O (Multiset.mem_of_le hF'F hO)
      have hdis : Disjoint H O := Finset.disjoint_of_subset_right hOU hHU
      have hz : ∀ y ∈ O, cnt A' y = 0 := by
        intro y hy
        have h1 := cnt_mono hA' y
        rw [cnt_cons, ite_eq_left (show y ∈ hubify H O from Finset.mem_union_right _ hy),
          hcntS y (hOU hy)] at h1
        omega
      refine ⟨?_, x, (show x ∈ hubify H O from Finset.mem_union_right _ hx),
        by simp [capCnt, hz x hx]⟩
      rw [load_hubify _ hdis]
      have h1 : load (capCnt 1 A') H ≤ H.card := by
        unfold load; rw [Finset.card_eq_sum_ones]
        exact Finset.sum_le_sum fun p _ => min_le_left _ _
      have h2 : load (capCnt 1 A') O = 0 :=
        Finset.sum_eq_zero fun y hy => by simp [capCnt, hz y hy]
      omega

end LawHub
