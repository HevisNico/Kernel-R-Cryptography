import HostMap

/-! # Selection and conditioning for Lemma 3.2′: pairwise non-close constraints

Context. Lemma 3.2′ of HOST-MAP §3.2′ (degree 1, robustly) bounds the bias
`|E_z χ_g(F_H z)|` of a character with `r(g)` active constraints by `ρ_p^{⌈r(g)/D_Δ⌉}`, where
`D_Δ = 1 + 3(Δ − 1)(2Δ − 1)` (`64` at `Δ = 4`). Its step (b) is combinatorial: among the active
constraints a greedy choice gives `⌈r/D_Δ⌉` pairwise non-close ones, `C`; after fixing every
variable outside `⋃_{j ∈ C} vars(j)`, a constraint `i ∉ C` meets at most one `vars(j)`, and in at
most two variables (simplicity), so the conditional expectation factors over `j ∈ C`. This file,
by collaborator LC, formalises that combinatorial step. It reuses `HostMap.Simple`.

Setting. A host has `m` constraints over `n` variables with scopes `W : Fin m → Fin 3 → Fin n`
(positions `0, 1, 2`). `vars W j` is the variable set of `j` (the image of `W j`, at most three
elements). `Meet W i j` : the constraints `i` and `j` share a variable. `Close W j j'` : some
constraint `i` meets both `j` and `j'`; taking `i = j` this includes `Meet W j j'`, and
`close_iff` is the paper's wording (`j` and `j'` share a variable, or a third constraint meets
both). `occ W v` is the set of constraints containing the variable `v`, and `MaxDeg W Δ` says
that every variable lies in at most `Δ` constraints. `closeNbhd W j` is the set of constraints
`j' ≠ j` close to `j`, and `dDelta Δ = 1 + 3(Δ − 1)(2Δ − 1)` (truncated subtraction in `ℕ`).

Main statements
1. `exists_independent_subset` (generic greedy lemma) : for a symmetric relation `R` on a type
   `α` and a finite set `S` in which every `x` has at most `D` neighbours `y ≠ x`, some `C ⊆ S` is
   pairwise non-related (`R`-independent) with `|S| ≤ (D + 1)|C|`.
2. **`card_closeNbhd_le`** : on every host of maximum degree `Δ`, every constraint is close to at
   most `3(Δ − 1)(2Δ − 1)` others: at most `3(Δ − 1)` constraints meet `j`, and each such `i`
   has at most two positions outside `vars(j)`, each in at most `Δ − 1` constraints other than
   `i`. This is the paper's exact constant, and it needs neither simplicity nor distinct
   variables in a scope (repetitions only shrink the count).
3. **`exists_select`** : for every finite set `S` of constraints there is `C ⊆ S`, pairwise
   non-close, with `|S| ≤ D_Δ |C|`; `exists_select_ceil` : equivalently `⌈|S| / D_Δ⌉ ≤ |C|`,
   with the ceiling written `(|S| + D_Δ - 1) / D_Δ` in `ℕ`.
   `dDelta_four` : `D_4 = 64`.
4. Conditioning, for `C` pairwise non-close. `meet_unique` : any constraint `i` meets at most one
   `j ∈ C` (`card_filter_meet_le_one`); `disjoint_vars` : distinct members of `C` have disjoint
   variable sets. On a simple host, `card_inter_vars_le_two` : two distinct constraints share at
   most two variables; **`conditioning`** bundles these: for `i ∉ C`, `i` meets at most one
   `j ∈ C`, shares at most two variables with each `j ∈ C`, and
   `|vars(i) ∩ ⋃_{j ∈ C} vars(j)| ≤ 2` (`card_inter_biUnion_le_two`).
5. Non-vacuity. `maxDeg_card` : every host has maximum degree at most `m`, so `MaxDeg` is a
   genuine (satisfiable) hypothesis; `close_of_meet`, `meet_self` : closeness is not empty.

Comparison with the paper. This is the selection and conditioning step (b) of Lemma 3.2′ in
HOST-MAP §3.2′ (paper, refereed by R12), with the paper's constant `D_Δ = 1 + 3(Δ − 1)(2Δ − 1)`.
The selection is stated for an arbitrary finite set `S` of constraints (in the paper, the `r(g)`
active constraints); the bound on closeness holds on every host of maximum degree `Δ`, and only
the conditioning bound "at most two shared variables" uses `HostMap.Simple`. Uniqueness of the
met member of `C` holds for every constraint `i`, in `C` or not. The analytic parts of Lemma 3.2′
(the bound (L), the factorisation of the conditional expectation, the estimates (a), (c), (d))
are outside this file: they are proved in the paper and are not formalised here.

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only.
-/

namespace AffineSelect

open Finset

/-! ## The generic greedy lemma -/

section Greedy

variable {α : Type*} [DecidableEq α]

/-- **Greedy selection.** For a symmetric relation `R`, if every element of a finite set `S` has
at most `D` neighbours `y ≠ x` in `S`, then `S` contains an `R`-independent subset `C` with
`|S| ≤ (D + 1)|C|`. -/
theorem exists_independent_subset (R : α → α → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y → R y x) (D : ℕ) (S : Finset α)
    (hdeg : ∀ x ∈ S, (S.filter (fun y => y ≠ x ∧ R x y)).card ≤ D) :
    ∃ C ⊆ S, (C : Set α).Pairwise (fun x y => ¬ R x y) ∧ S.card ≤ (D + 1) * C.card := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨∅, empty_subset _, by simp, by simp⟩
    set T := S.filter (fun y => y ≠ x ∧ ¬ R x y) with hT
    have hxT : x ∉ T := fun h => (mem_filter.1 h).2.1 rfl
    have hTS : T ⊂ S := ⟨filter_subset _ _, fun h => hxT (h hx)⟩
    have hdegT : ∀ y ∈ T, (T.filter (fun z => z ≠ y ∧ R y z)).card ≤ D := fun y hy =>
      (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
        (hdeg y (filter_subset _ _ hy))
    obtain ⟨C, hCT, hCp, hCc⟩ := ih T hTS hdegT
    have hxC : x ∉ C := fun h => hxT (hCT h)
    refine ⟨insert x C, insert_subset hx (hCT.trans (filter_subset _ _)), ?_, ?_⟩
    · rw [coe_insert, Set.pairwise_insert]
      refine ⟨hCp, fun y hy _ => ?_⟩
      have hxy : ¬ R x y := (mem_filter.1 (hCT hy)).2.2
      exact ⟨hxy, fun h => hxy (hsymm _ _ h)⟩
    · rw [card_insert_of_notMem hxC, mul_add, mul_one]
      have hsplit := card_filter_add_card_filter_not (s := S) (fun y => y ≠ x ∧ ¬ R x y)
      have hrest : (S.filter (fun y => ¬ (y ≠ x ∧ ¬ R x y))).card ≤ D + 1 := by
        have hsub : S.filter (fun y => ¬ (y ≠ x ∧ ¬ R x y)) ⊆
            insert x (S.filter (fun y => y ≠ x ∧ R x y)) := by
          intro y hy
          obtain ⟨hyS, hy⟩ := mem_filter.1 hy
          rw [mem_insert, mem_filter]
          by_cases hyx : y = x
          · exact Or.inl hyx
          · exact Or.inr ⟨hyS, hyx, by_contra fun h => hy ⟨hyx, h⟩⟩
        exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by
          have := hdeg x hx
          omega))
      rw [← hT] at hsplit
      omega

end Greedy

/-! ## Closeness on a host -/

section Host

variable {n m : ℕ}

/-- The variable set of the constraint `j`: the image of its scope (at most three elements). -/
def vars (W : Fin m → Fin 3 → Fin n) (j : Fin m) : Finset (Fin n) :=
  univ.image (W j)

theorem mem_vars {W : Fin m → Fin 3 → Fin n} {j : Fin m} {v : Fin n} :
    v ∈ vars W j ↔ ∃ r, W j r = v := by
  simp [vars]

/-- The constraints `i` and `j` share a variable. -/
def Meet (W : Fin m → Fin 3 → Fin n) (i j : Fin m) : Prop :=
  ∃ r s, W i r = W j s

instance (W : Fin m → Fin 3 → Fin n) : DecidableRel (Meet W) := fun i j => by
  unfold Meet; infer_instance

theorem meet_self (W : Fin m → Fin 3 → Fin n) (j : Fin m) : Meet W j j :=
  ⟨0, 0, rfl⟩

theorem Meet.symm {W : Fin m → Fin 3 → Fin n} {i j : Fin m} (h : Meet W i j) : Meet W j i := by
  obtain ⟨r, s, h⟩ := h
  exact ⟨s, r, h.symm⟩

theorem meet_of_mem {W : Fin m → Fin 3 → Fin n} {i j : Fin m} {v : Fin n}
    (hi : v ∈ vars W i) (hj : v ∈ vars W j) : Meet W i j := by
  obtain ⟨r, rfl⟩ := mem_vars.1 hi
  obtain ⟨s, hs⟩ := mem_vars.1 hj
  exact ⟨r, s, hs.symm⟩

/-- Closeness: some constraint `i` meets both `j` and `j'` (distance at most `2` in the graph of
constraints sharing a variable). With `i = j` this contains `Meet W j j'`; see `close_iff`. -/
def Close (W : Fin m → Fin 3 → Fin n) (j j' : Fin m) : Prop :=
  ∃ i, Meet W i j ∧ Meet W i j'

instance (W : Fin m → Fin 3 → Fin n) : DecidableRel (Close W) := fun j j' => by
  unfold Close; infer_instance

theorem Close.symm {W : Fin m → Fin 3 → Fin n} {j j' : Fin m} (h : Close W j j') :
    Close W j' j := by
  obtain ⟨i, h, h'⟩ := h
  exact ⟨i, h', h⟩

theorem close_of_meet {W : Fin m → Fin 3 → Fin n} {j j' : Fin m} (h : Meet W j j') :
    Close W j j' :=
  ⟨j, meet_self W j, h⟩

/-- The paper's wording: `j` and `j'` share a variable, or a third constraint meets both. -/
theorem close_iff {W : Fin m → Fin 3 → Fin n} {j j' : Fin m} :
    Close W j j' ↔ Meet W j j' ∨ ∃ i, i ≠ j ∧ i ≠ j' ∧ Meet W i j ∧ Meet W i j' := by
  constructor
  · rintro ⟨i, h, h'⟩
    by_cases hij : i = j
    · subst hij; exact Or.inl h'
    by_cases hij' : i = j'
    · subst hij'; exact Or.inl h.symm
    exact Or.inr ⟨i, hij, hij', h, h'⟩
  · rintro (h | ⟨i, -, -, h, h'⟩)
    · exact close_of_meet h
    · exact ⟨i, h, h'⟩

/-- The constraints containing the variable `v`. -/
def occ (W : Fin m → Fin 3 → Fin n) (v : Fin n) : Finset (Fin m) :=
  univ.filter (fun j => ∃ r, W j r = v)

/-- Maximum degree at most `Δ`: every variable lies in at most `Δ` constraints. -/
def MaxDeg (W : Fin m → Fin 3 → Fin n) (Δ : ℕ) : Prop :=
  ∀ v, (occ W v).card ≤ Δ

/-- Every host has maximum degree at most `m` (so `MaxDeg` is a satisfiable hypothesis). -/
theorem maxDeg_card (W : Fin m → Fin 3 → Fin n) : MaxDeg W m := fun v =>
  (card_le_univ _).trans (by simp)

/-- The constraints `j' ≠ j` close to `j`. -/
def closeNbhd (W : Fin m → Fin 3 → Fin n) (j : Fin m) : Finset (Fin m) :=
  univ.filter (fun j' => j' ≠ j ∧ Close W j j')

/-- The selection constant `D_Δ = 1 + 3(Δ − 1)(2Δ − 1)` of Lemma 3.2′. -/
def dDelta (Δ : ℕ) : ℕ :=
  1 + 3 * (Δ - 1) * (2 * Δ - 1)

theorem dDelta_four : dDelta 4 = 64 := rfl

theorem dDelta_pos (Δ : ℕ) : 0 < dDelta Δ := by
  unfold dDelta; omega

/-- If the constraint `i` contains `v`, at most `Δ − 1` other constraints contain `v`. -/
theorem card_occ_erase_le {W : Fin m → Fin 3 → Fin n} {Δ : ℕ} (hdeg : MaxDeg W Δ) {v : Fin n}
    {i : Fin m} (hi : i ∈ occ W v) : ((occ W v).erase i).card ≤ Δ - 1 := by
  rw [card_erase_of_mem hi]
  exact Nat.sub_le_sub_right (hdeg v) 1

/-- **Bound (1) of step (b)**: on a host of maximum degree `Δ`, every constraint is close to at
most `3(Δ − 1)(2Δ − 1)` others. No simplicity is needed. -/
theorem card_closeNbhd_le {W : Fin m → Fin 3 → Fin n} {Δ : ℕ} (hdeg : MaxDeg W Δ) (j : Fin m) :
    (closeNbhd W j).card ≤ 3 * (Δ - 1) * (2 * Δ - 1) := by
  -- the constraints `i ≠ j` that meet `j`
  set A := univ.filter (fun i => i ≠ j ∧ Meet W i j)
  have hAcard : A.card ≤ 3 * (Δ - 1) := by
    have hsub : A ⊆ univ.biUnion (fun r : Fin 3 => (occ W (W j r)).erase j) := by
      intro i hi
      obtain ⟨hij, r', r, h⟩ := (mem_filter.1 hi).2
      exact mem_biUnion.2 ⟨r, mem_univ _, mem_erase.2 ⟨hij, mem_filter.2 ⟨mem_univ _, r', h⟩⟩⟩
    calc A.card ≤ (univ.biUnion (fun r : Fin 3 => (occ W (W j r)).erase j)).card :=
          card_le_card hsub
      _ ≤ ∑ r : Fin 3, ((occ W (W j r)).erase j).card := card_biUnion_le
      _ ≤ ∑ _r : Fin 3, (Δ - 1) :=
          sum_le_sum fun r _ => card_occ_erase_le hdeg (mem_filter.2 ⟨mem_univ _, r, rfl⟩)
      _ = 3 * (Δ - 1) := by simp
  -- each `i ∈ A` has at most two positions outside `vars(j)`
  have hout : ∀ i ∈ A, (univ.filter (fun s => ∀ r, W j r ≠ W i s)).card ≤ 2 := by
    intro i hi
    obtain ⟨-, s₀, r₀, h₀⟩ := (mem_filter.1 hi).2
    have hsub : univ.filter (fun s => ∀ r, W j r ≠ W i s) ⊆ univ.erase s₀ := by
      intro s hs
      refine mem_erase.2 ⟨?_, mem_univ _⟩
      rintro rfl
      exact (mem_filter.1 hs).2 r₀ h₀.symm
    exact (card_le_card hsub).trans (by simp [card_erase_of_mem])
  -- the constraints `j' ≠ i` through such a position of some `i ∈ A`
  set B := A.biUnion (fun i => (univ.filter (fun s => ∀ r, W j r ≠ W i s)).biUnion
    (fun s => (occ W (W i s)).erase i))
  have hBcard : B.card ≤ A.card * (2 * (Δ - 1)) := by
    calc B.card ≤ ∑ i ∈ A, ((univ.filter (fun s => ∀ r, W j r ≠ W i s)).biUnion
          (fun s => (occ W (W i s)).erase i)).card := card_biUnion_le
      _ ≤ ∑ _i ∈ A, 2 * (Δ - 1) := by
          refine sum_le_sum fun i hi => ?_
          calc _ ≤ ∑ s ∈ univ.filter (fun s => ∀ r, W j r ≠ W i s),
                ((occ W (W i s)).erase i).card := card_biUnion_le
            _ ≤ ∑ _s ∈ univ.filter (fun s => ∀ r, W j r ≠ W i s), (Δ - 1) :=
                sum_le_sum fun s _ =>
                  card_occ_erase_le hdeg (mem_filter.2 ⟨mem_univ _, s, rfl⟩)
            _ = (univ.filter (fun s => ∀ r, W j r ≠ W i s)).card * (Δ - 1) := by
                rw [sum_const, smul_eq_mul]
            _ ≤ 2 * (Δ - 1) := Nat.mul_le_mul_right _ (hout i hi)
      _ = A.card * (2 * (Δ - 1)) := by rw [sum_const, smul_eq_mul]
  -- every constraint close to `j` is in `A ∪ B`
  have hcover : closeNbhd W j ⊆ A ∪ B := by
    intro j' hj'
    obtain ⟨hne, i, hij, hij'⟩ := (mem_filter.1 hj').2
    by_cases hd : Meet W j' j
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hne, hd⟩)
    · refine mem_union_right _ ?_
      have hi : i ≠ j := by
        rintro rfl
        exact hd hij'.symm
      have hi' : i ≠ j' := by
        rintro rfl
        exact hd hij
      obtain ⟨s, t, hst⟩ := hij'
      refine mem_biUnion.2 ⟨i, mem_filter.2 ⟨mem_univ _, hi, hij⟩, mem_biUnion.2 ⟨s, ?_, ?_⟩⟩
      · exact mem_filter.2 ⟨mem_univ _, fun r hr => hd ⟨t, r, hst.symm.trans hr.symm⟩⟩
      · exact mem_erase.2 ⟨hi'.symm, mem_filter.2 ⟨mem_univ _, t, hst.symm⟩⟩
  calc (closeNbhd W j).card ≤ (A ∪ B).card := card_le_card hcover
    _ ≤ A.card + B.card := card_union_le _ _
    _ ≤ A.card + A.card * (2 * (Δ - 1)) := Nat.add_le_add_left hBcard _
    _ = A.card * (2 * (Δ - 1) + 1) := by ring
    _ ≤ 3 * (Δ - 1) * (2 * (Δ - 1) + 1) := Nat.mul_le_mul_right _ hAcard
    _ = 3 * (Δ - 1) * (2 * Δ - 1) := by
        rcases Nat.eq_zero_or_pos Δ with rfl | hΔ
        · simp
        · congr 1
          omega

/-! ## The selection -/

/-- **Selection (step (b) of Lemma 3.2′)**: on a host of maximum degree `Δ`, every finite set
`S` of constraints contains a pairwise non-close `C` with `|S| ≤ D_Δ |C|`. -/
theorem exists_select {W : Fin m → Fin 3 → Fin n} {Δ : ℕ} (hdeg : MaxDeg W Δ)
    (S : Finset (Fin m)) :
    ∃ C ⊆ S, (C : Set (Fin m)).Pairwise (fun j j' => ¬ Close W j j') ∧
      S.card ≤ dDelta Δ * C.card := by
  obtain ⟨C, hCS, hC, hcard⟩ := exists_independent_subset (Close W)
    (fun _ _ h => h.symm) (3 * (Δ - 1) * (2 * Δ - 1)) S
    (fun x _ => (card_le_card (filter_subset_filter _ (subset_univ S))).trans
      (card_closeNbhd_le hdeg x))
  exact ⟨C, hCS, hC, by rwa [dDelta, add_comm]⟩

/-- The selection in the paper's form `|C| ≥ ⌈|S| / D_Δ⌉`, with the ceiling written in `ℕ` as
`(|S| + D_Δ - 1) / D_Δ`. -/
theorem exists_select_ceil {W : Fin m → Fin 3 → Fin n} {Δ : ℕ} (hdeg : MaxDeg W Δ)
    (S : Finset (Fin m)) :
    ∃ C ⊆ S, (C : Set (Fin m)).Pairwise (fun j j' => ¬ Close W j j') ∧
      (S.card + dDelta Δ - 1) / dDelta Δ ≤ C.card := by
  obtain ⟨C, hCS, hC, hcard⟩ := exists_select hdeg S
  refine ⟨C, hCS, hC, ?_⟩
  have hD := dDelta_pos Δ
  rw [Nat.div_le_iff_le_mul_add_pred hD]
  omega

/-! ## Conditioning -/

/-- In a pairwise non-close set `C`, every constraint `i` meets at most one member of `C`. -/
theorem meet_unique {W : Fin m → Fin 3 → Fin n} {C : Finset (Fin m)}
    (hC : (C : Set (Fin m)).Pairwise (fun j j' => ¬ Close W j j')) (i : Fin m) {j j' : Fin m}
    (hj : j ∈ C) (hj' : j' ∈ C) (h : Meet W i j) (h' : Meet W i j') : j = j' := by
  by_contra hne
  exact hC hj hj' hne ⟨i, h, h'⟩

theorem card_filter_meet_le_one {W : Fin m → Fin 3 → Fin n} {C : Finset (Fin m)}
    (hC : (C : Set (Fin m)).Pairwise (fun j j' => ¬ Close W j j')) (i : Fin m) :
    (C.filter (fun j => Meet W i j)).card ≤ 1 :=
  card_le_one.2 fun _ hj _ hj' =>
    meet_unique hC i (mem_filter.1 hj).1 (mem_filter.1 hj').1 (mem_filter.1 hj).2
      (mem_filter.1 hj').2

/-- Distinct members of a pairwise non-close set have disjoint variable sets. -/
theorem disjoint_vars {W : Fin m → Fin 3 → Fin n} {C : Finset (Fin m)}
    (hC : (C : Set (Fin m)).Pairwise (fun j j' => ¬ Close W j j')) {j j' : Fin m}
    (hj : j ∈ C) (hj' : j' ∈ C) (hne : j ≠ j') : Disjoint (vars W j) (vars W j') :=
  disjoint_left.2 fun _ hv hv' => hC hj hj' hne (close_of_meet (meet_of_mem hv hv'))

/-- On a simple host, two distinct constraints share at most two variables. -/
theorem card_inter_vars_le_two {W : Fin m → Fin 3 → Fin n} (hW : HostMap.Simple W)
    {i j : Fin m} (hij : i ≠ j) : (vars W i ∩ vars W j).card ≤ 2 := by
  obtain ⟨r, hr⟩ := hW.exists_not_mem hij
  have hsub : vars W i ∩ vars W j ⊆ (vars W j).erase (W j r) := by
    intro v hv
    obtain ⟨hvi, hvj⟩ := mem_inter.1 hv
    refine mem_erase.2 ⟨?_, hvj⟩
    rintro rfl
    obtain ⟨r', hr'⟩ := mem_vars.1 hvi
    exact hr r' hr'
  calc (vars W i ∩ vars W j).card ≤ ((vars W j).erase (W j r)).card := card_le_card hsub
    _ = (vars W j).card - 1 := card_erase_of_mem (mem_vars.2 ⟨r, rfl⟩)
    _ ≤ 3 - 1 := Nat.sub_le_sub_right (card_image_le.trans (by simp)) 1

/-- On a simple host, a constraint `i ∉ C` shares at most two variables with the union of the
variable sets of a pairwise non-close `C`. -/
theorem card_inter_biUnion_le_two {W : Fin m → Fin 3 → Fin n} (hW : HostMap.Simple W)
    {C : Finset (Fin m)} (hC : (C : Set (Fin m)).Pairwise (fun j j' => ¬ Close W j j'))
    {i : Fin m} (hi : i ∉ C) : (vars W i ∩ C.biUnion (vars W)).card ≤ 2 := by
  by_cases h : ∃ j ∈ C, Meet W i j
  · obtain ⟨j, hj, hij⟩ := h
    have hsub : vars W i ∩ C.biUnion (vars W) ⊆ vars W i ∩ vars W j := by
      intro v hv
      obtain ⟨hvi, hvC⟩ := mem_inter.1 hv
      obtain ⟨j', hj', hvj'⟩ := mem_biUnion.1 hvC
      obtain rfl := meet_unique hC i hj' hj (meet_of_mem hvi hvj') hij
      exact mem_inter.2 ⟨hvi, hvj'⟩
    exact (card_le_card hsub).trans (card_inter_vars_le_two hW fun h => hi (h ▸ hj))
  · have hempty : vars W i ∩ C.biUnion (vars W) = ∅ := by
      refine eq_empty_of_forall_notMem fun v hv => h ?_
      obtain ⟨hvi, hvC⟩ := mem_inter.1 hv
      obtain ⟨j, hj, hvj⟩ := mem_biUnion.1 hvC
      exact ⟨j, hj, meet_of_mem hvi hvj⟩
    simp [hempty]

/-- **Conditioning (step (b) of Lemma 3.2′)**: on a simple host, for a pairwise non-close set
`C` and a constraint `i ∉ C`: `i` meets at most one member of `C`, shares at most two variables
with each member of `C`, and at most two variables with `⋃_{j ∈ C} vars(j)`; distinct members of
`C` have disjoint variable sets. -/
theorem conditioning {W : Fin m → Fin 3 → Fin n} (hW : HostMap.Simple W) {C : Finset (Fin m)}
    (hC : (C : Set (Fin m)).Pairwise (fun j j' => ¬ Close W j j')) {i : Fin m} (hi : i ∉ C) :
    (C.filter (fun j => Meet W i j)).card ≤ 1 ∧
      (∀ j ∈ C, (vars W i ∩ vars W j).card ≤ 2) ∧
      (vars W i ∩ C.biUnion (vars W)).card ≤ 2 ∧
      (C : Set (Fin m)).Pairwise (fun j j' => Disjoint (vars W j) (vars W j')) :=
  ⟨card_filter_meet_le_one hC i,
    fun _ hj => card_inter_vars_le_two hW fun h => hi (h ▸ hj),
    card_inter_biUnion_le_two hW hC hi,
    fun _ hj _ hj' hne => disjoint_vars hC hj hj' hne⟩

end Host

end AffineSelect
