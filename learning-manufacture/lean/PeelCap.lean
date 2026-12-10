import KUniform

/-! # The corrected Theorem A and the peeling cap

This file machine-checks the correction of Theorem A and the peeling cap that
follows from it (`last-gate/CIRCUIT-RUNGS.md`, §5.5, after the erratum). Both are derived on paper
from the lemmas of `KUniform.lean`, which are used here as they stand: the closing costs
(`closeCost`, `Lside`), the terminals (`terminals`, `scaleTerminals`), Lemma 1
(`lt_Lside_of_kPeel`), Lemma 3 on both sides (`boundary_bound`, `boundary_bound_three`) and the
counting bound (`counting_bound_kPeel`).

Setting. As in `KUniform.lean` (namespace `KUniform`): a host with `m` constraints over `n`
variables and scopes `W : Fin m → Fin 3 → Fin n`, injective (`hW`), every variable of degree `4`
(`hdeg`), and a cut `J` with sides `S ∈ {J, Jᶜ}`. For a free variable `v` of `S` and a constraint
`j ∋ v`, `s(v, j) = sideSum W (closeCost W S) v j`, and `s₁(v)` is the least of the four values
`s(v, j)`. At the threshold `θ`, `v` is a core (`IsCore`) iff `s₁(v) ≥ θ` and a terminal
otherwise. `τ(θ)` counts the terminals at `θ` (`terminals W S θ`) and `τ₅` the terminals of
scale `5` at `5` (`scaleTerminals W S 5`, the terminals with `c(v, j) ∈ {3, 4}` at some `j ∋ v`),
both summed over the two sides.

Main results
1. The `τ₅`. `exists_bad_of_terminal_three` : Lemma 2 at `θ = 3`. If `L_S ≥ c + 2`, a terminal
   at `3` (`s₁ ≤ 2`) has a constraint `j_b ∋ v` with `s(v, j_b) ≤ 2` and `c(v, j_b) ≥ c`, and
   `c(v, j) ≤ 2` at the others; for `c ≥ 3`, `s(v, j_b) = s₁` and `c(v, j_b) = s₂`, so the
   `s₂ ≥ 11` of §5.5 is the case `c = 11`. `scaleTerminals_five_eq` : if `L_S ≥ 7`, the terminals of
   scale `5` are the terminals at `5` that are not terminals at `3`.
   `mem_scaleTerminals_five_iff` : they are exactly the free variables with `s₁ ∈ {3, 4}`, so
   the `τ₅` of `KUniform.lean` is that of §5.5.
   `card_terminals_five` : `τ(5) = τ(3) + τ₅` on each side.
2. The corrected Theorem A. `theoremA_corrected` : `L_J, L_{Jᶜ} ≥ 13` give
   `12|∂J| ≤ 4n + τ₅`, i.e. `|∂J| ≤ n/3 + τ₅/12`: twice `boundary_bound_three` plus
   `boundary_bound` at `θ = 5`. `card_scaleTerminals_le` : `τ₅ ≤ n − |∂J|`, so
   `thirteen_mul_boundary_le` : `13|∂J| ≤ 5n`.
3. The peeling cap. `peeling_cap` : on a nonempty such host, `d_J, d_{Jᶜ} > k` with `k ≥ 12`
   give `τ₅ ≥ 24k` and `39k ≤ n`. `le_max_of_kPeel` : two-sided `k`-peeling forces
   `k ≤ max(11, ⌊n/39⌋)`.

Comparison with the paper. The paper obtains the disjoint decomposition `τ(5) = τ(3) + τ₅` from
`L ≥ 13` through `s₂ ≥ 11`; it only needs injective scopes and `L_S ≥ 7` (`s₂ ≥ 5`) for
disjointness, and degrees `≥ 2` for the cover (`scaleTerminals_five_eq`). The paper's remark that at
`θ = 3` every terminal has scale `3` is not needed: `boundary_bound_three` only uses
`τ_3 ≤ τ(3)`. The bounds are stated in `ℕ`:
`|∂J| ≤ n/3 + τ₅/12` as `12|∂J| ≤ 4n + τ₅`, `|∂J| ≤ 5n/13` as `13|∂J| ≤ 5n`, `k ≤ n/39` as
`39k ≤ n`. Sanity check (not formalised): the counterexample to Theorem A (§5.5,
`last-gate/kp_theoremA_cex.py`) has `n = 2919N/4`, `3|∂J| = n + 3N/4` and `τ₅ = 12N` (the `3N`
variables `T₃` and the `9N` variables `T₄` of side `J`; side `Jᶜ` has no terminal), so it meets
the corrected bound: `12|∂J| = 2922N ≤ 4n + τ₅ = 2931N`.

Not formalised. Corollary A (`min(d_J, d_{Jᶜ}) ≤ 12` on every 4-regular host) is open, and
so is the range `k ≤ 11` of the peeling cap. Theorem B, Theorem C (repaired) and
Corollary B′, with the corrected constants (`5n/13`, `max(11, n/39)`, `0.1385`), are not
formalised, nor are the general-degree form of Theorem A (false) and the remark "one side is not
enough".
-/

namespace KUniform

open Finset GadgetCurriculum

section ENatFacts

/-- In `ℕ∞`: `a + b ≥ c + 2` and `b < 3` give `a ≥ c`. -/
theorem enat_le_of_le_add_two {c : ℕ} {a b : ℕ∞} (h : ((c + 2 : ℕ) : ℕ∞) ≤ a + b)
    (hb : b < 3) : (c : ℕ∞) ≤ a := by
  induction a using ENat.recTopCoe with
  | top => exact le_top
  | coe a =>
    induction b using ENat.recTopCoe with
    | top => exact absurd hb (not_lt.2 le_top)
    | coe b =>
      rw [← ENat.natCast_add, ENat.natCast_le_natCast] at h
      have hb' : b < 3 := by exact_mod_cast hb
      exact ENat.natCast_le_natCast.2 (by omega)

/-- In `ℕ∞`: `x < 3` gives `2x < 5`. -/
theorem enat_two_mul_lt_five {x : ℕ∞} (h : x < 3) : 2 * x < 5 := by
  induction x using ENat.recTopCoe with
  | top => exact absurd h (not_lt.2 le_top)
  | coe x =>
    have hx : x < 3 := by exact_mod_cast h
    have e : (2 : ℕ∞) * x = ((2 * x : ℕ) : ℕ∞) := by push_cast; rfl
    rw [e]
    exact_mod_cast (by omega : 2 * x < 5)

/-- In `ℕ∞`: `x ≥ 3` gives `2x ≥ 5`. -/
theorem enat_five_le_two_mul {x : ℕ∞} (h : 3 ≤ x) : (5 : ℕ∞) ≤ 2 * x := by
  induction x using ENat.recTopCoe with
  | top => simp
  | coe x =>
    have hx : 3 ≤ x := by exact_mod_cast h
    have e : (2 : ℕ∞) * x = ((2 * x : ℕ) : ℕ∞) := by push_cast; rfl
    rw [e]
    exact_mod_cast (by omega : 5 ≤ 2 * x)

end ENatFacts

/-! ## The terminals at `θ = 3` and `θ = 5` -/

section Scale

variable {n m : ℕ} {W : Fin m → Fin 3 → Fin n} {S : Finset (Fin m)}

/-- The terminals are monotone in the threshold. -/
theorem terminals_mono {θ θ' : ℕ} (h : θ ≤ θ') : terminals W S θ ⊆ terminals W S θ' := by
  intro v hv
  obtain ⟨hvF, hnc⟩ := mem_filter.1 hv
  refine mem_filter.2 ⟨hvF, fun hc => hnc fun j hj => le_trans ?_ (hc j hj)⟩
  exact_mod_cast h

/-- **Lemma 2 at `θ = 3`.** If `L_S ≥ c + 2`, a terminal `v` at the threshold `3` (`s₁ ≤ 2`) has
a constraint `j_b ∋ v` with `s(v, j_b) < 3` and `c(v, j_b) ≥ c`, and `c(v, j) < 3` at its other
constraints. For `c ≥ 3`, `s(v, j_b) = s₁` and `c(v, j_b) = s₂`; the `s₂ ≥ 11` of §5.5 under
`L_S ≥ 13` is the case `c = 11`. -/
theorem exists_bad_of_terminal_three (hW : ∀ j, Function.Injective (W j)) {c : ℕ}
    (hL : ∀ j ∈ S, ((c + 2 : ℕ) : ℕ∞) ≤ cost W S j) {v : Fin n} (hv : v ∈ terminals W S 3) :
    ∃ jb, (∃ r, W jb r = v) ∧ sideSum W (closeCost W S) v jb < 3 ∧
      (c : ℕ∞) ≤ closeCost W S v jb ∧
      ∀ j, (∃ r, W j r = v) → j ≠ jb → closeCost W S v j < 3 := by
  obtain ⟨hvF, hnc⟩ := mem_filter.1 hv
  simp only [IsCore, not_forall, not_le] at hnc
  obtain ⟨jb, ⟨r₀, hr₀⟩, hs⟩ := hnc
  have hjb : jb ∈ S := mem_of_mem_freeVars hvF ⟨r₀, hr₀⟩
  have hc := hL jb hjb
  rw [cost_eq_add (hW jb) r₀, hr₀] at hc
  refine ⟨jb, ⟨r₀, hr₀⟩, hs, enat_le_of_le_add_two hc hs, fun j hj hne => ?_⟩
  exact (closeCost_le_sideSum (mem_freeVars.1 hvF).2 hjb (Ne.symm hne) ⟨r₀, hr₀⟩).trans_lt hs

/-- **Disjointness.** If `L_S ≥ 7`, a terminal at the threshold `3` is not a terminal of scale
`5`: its closing costs are `≤ 2` or `≥ 5`. -/
theorem notMem_scaleTerminals_five (hW : ∀ j, Function.Injective (W j))
    (hL : ∀ j ∈ S, (7 : ℕ∞) ≤ cost W S j) {v : Fin n} (hv : v ∈ terminals W S 3) :
    v ∉ scaleTerminals W S 5 := by
  obtain ⟨jb, -, -, h5, hlt⟩ := exists_bad_of_terminal_three hW (c := 5) hL hv
  intro hs
  obtain ⟨j, hj, hc5, h2c⟩ := (mem_filter.1 hs).2
  by_cases hne : j = jb
  · subst hne
    exact absurd hc5 (not_lt.2 h5)
  · exact absurd h2c (not_le.2 (enat_two_mul_lt_five (hlt j hj hne)))

/-- **Cover.** With all degrees `≥ 2`, a terminal at the threshold `5` that is not a terminal at
`3` is a terminal of scale `5`: at a constraint `j` other than one with `s(v, j₀) < 5`,
`3 ≤ c(v, j) ≤ s(v, j₀) < 5`. -/
theorem mem_scaleTerminals_five (hdeg : ∀ v, 2 ≤ varDegree W v) {v : Fin n}
    (hv5 : v ∈ terminals W S 5) (hv3 : v ∉ terminals W S 3) : v ∈ scaleTerminals W S 5 := by
  obtain ⟨hvF, hnc⟩ := mem_filter.1 hv5
  have hcore : IsCore W S 3 v := by
    by_contra h
    exact hv3 (mem_filter.2 ⟨hvF, h⟩)
  simp only [IsCore, not_forall, not_le] at hnc
  obtain ⟨j₀, hj₀, hs⟩ := hnc
  obtain ⟨j, hj, hne⟩ := exists_mem_ne (lt_of_lt_of_le one_lt_two (hdeg v)) j₀
  have hvj : ∃ r, W j r = v := (mem_filter.1 hj).2
  have hvb := (mem_freeVars.1 hvF).2
  have hup : closeCost W S v j < 5 :=
    (closeCost_le_sideSum hvb (mem_of_mem_freeVars hvF hj₀) (Ne.symm hne) hj₀).trans_lt hs
  have hlo : (3 : ℕ∞) ≤ closeCost W S v j :=
    le_closeCost hvb fun j' _ _ hvj' => hcore j' hvj'
  exact mem_filter.2 ⟨hv5, j, hvj, hup, enat_five_le_two_mul hlo⟩

/-- **The terminals of scale `5`.** With injective scopes, all degrees `≥ 2` and `L_S ≥ 7`, the
terminals of scale `5` are the terminals at the threshold `5` that are not terminals at `3`. -/
theorem scaleTerminals_five_eq (hW : ∀ j, Function.Injective (W j))
    (hdeg : ∀ v, 2 ≤ varDegree W v) (hL : ∀ j ∈ S, (7 : ℕ∞) ≤ cost W S j) :
    scaleTerminals W S 5 = terminals W S 5 \ terminals W S 3 := by
  ext v
  refine ⟨fun hv => mem_sdiff.2 ⟨(mem_filter.1 hv).1, fun h3 =>
    notMem_scaleTerminals_five hW hL h3 hv⟩, fun hv => ?_⟩
  exact mem_scaleTerminals_five hdeg (mem_sdiff.1 hv).1 (mem_sdiff.1 hv).2

/-- **The `τ₅` of `KUniform.lean` is that of §5.5.** Under the hypotheses of
`scaleTerminals_five_eq`, `v` is a terminal of scale `5` iff `v` is free with `s₁(v) ∈ {3, 4}`:
`s(v, j) ≥ 3` at every constraint `j ∋ v` and `s(v, j) < 5` at one of them. -/
theorem mem_scaleTerminals_five_iff (hW : ∀ j, Function.Injective (W j))
    (hdeg : ∀ v, 2 ≤ varDegree W v) (hL : ∀ j ∈ S, (7 : ℕ∞) ≤ cost W S j) {v : Fin n} :
    v ∈ scaleTerminals W S 5 ↔ v ∈ freeVars W S ∧
      (∀ j, (∃ r, W j r = v) → (3 : ℕ∞) ≤ sideSum W (closeCost W S) v j) ∧
      ∃ j, (∃ r, W j r = v) ∧ sideSum W (closeCost W S) v j < 5 := by
  rw [scaleTerminals_five_eq hW hdeg hL, mem_sdiff, terminals, terminals, mem_filter,
    mem_filter]
  constructor
  · rintro ⟨⟨hvF, h5⟩, h3⟩
    refine ⟨hvF, ?_, ?_⟩
    · by_contra h
      exact h3 ⟨hvF, h⟩
    · simp only [IsCore, not_forall, not_le] at h5
      obtain ⟨j, hj, hs⟩ := h5
      exact ⟨j, hj, hs⟩
  · rintro ⟨hvF, h3, j, hj, hs⟩
    refine ⟨⟨hvF, fun hc => absurd (hc j hj) (not_le.2 hs)⟩, fun h => h.2 h3⟩

/-- **`τ(5) = τ(3) + τ₅` on each side.** With injective scopes, all degrees `≥ 2` and
`L_S ≥ 7`, the terminals at the threshold `5` are, disjointly, the terminals at `3` and the
terminals of scale `5`. -/
theorem card_terminals_five (hW : ∀ j, Function.Injective (W j))
    (hdeg : ∀ v, 2 ≤ varDegree W v) (hL : ∀ j ∈ S, (7 : ℕ∞) ≤ cost W S j) :
    (terminals W S 5).card = (terminals W S 3).card + (scaleTerminals W S 5).card := by
  have hsub : terminals W S 3 ⊆ terminals W S 5 := terminals_mono (by norm_num)
  rw [scaleTerminals_five_eq hW hdeg hL, card_sdiff_of_subset hsub]
  have := card_le_card hsub
  omega

/-- The terminals of scale `θ` are free variables. -/
theorem card_scaleTerminals_le_freeVars (θ : ℕ) :
    (scaleTerminals W S θ).card ≤ (freeVars W S).card :=
  card_le_card ((filter_subset _ _).trans (filter_subset _ _))

end Scale

/-! ## The corrected Theorem A and the peeling cap -/

section Cap

variable {n m : ℕ} {W : Fin m → Fin 3 → Fin n}

/-- **The corrected Theorem A.** On a host with injective scopes and all degrees `4`, if
`L_J, L_{Jᶜ} ≥ 13`, then `12|∂J| ≤ 4n + τ₅`, i.e. `|∂J| ≤ n/3 + τ₅/12`, where
`τ₅ = τ_{J,5} + τ_{Jᶜ,5}` counts the free variables of both sides with `s₁ ∈ {3, 4}`
(`mem_scaleTerminals_five_iff`). -/
theorem theoremA_corrected (hW : ∀ j, Function.Injective (W j))
    (hdeg : ∀ v, varDegree W v = 4) {J : Finset (Fin m)} (hLJ : (13 : ℕ∞) ≤ Lside W J)
    (hLJc : (13 : ℕ∞) ≤ Lside W Jᶜ) :
    12 * (boundary W J).card ≤
      4 * n + ((scaleTerminals W J 5).card + (scaleTerminals W Jᶜ 5).card) := by
  have h713 : (7 : ℕ∞) ≤ 13 := by norm_num
  have h7J := h713.trans hLJ
  have h7Jc := h713.trans hLJc
  have hdeg2 : ∀ v, 2 ≤ varDegree W v := fun v => by rw [hdeg v]; norm_num
  have h3 := boundary_bound_three hW hdeg h7J h7Jc
  have h5 := boundary_bound hW hdeg (θ := 5) (by norm_num) hLJ hLJc
  have e1 := card_terminals_five hW hdeg2 (le_iInf₂_iff.1 h7J)
  have e2 := card_terminals_five hW hdeg2 (le_iInf₂_iff.1 h7Jc)
  omega

/-- On a host where every variable has degree `4`, `τ₅ ≤ |F_J| + |F_{Jᶜ}| = n − |∂J|`. -/
theorem card_scaleTerminals_le (hdeg : ∀ v, varDegree W v = 4) (J : Finset (Fin m)) (θ : ℕ) :
    (scaleTerminals W J θ).card + (scaleTerminals W Jᶜ θ).card + (boundary W J).card ≤ n := by
  have hcov : ∀ v, ∃ j r, W j r = v := fun v => by
    have : 0 < varDegree W v := by rw [hdeg v]; norm_num
    obtain ⟨j, hj⟩ := card_pos.1 this
    exact ⟨j, (mem_filter.1 hj).2⟩
  have h1 := card_freeVars_add_card_freeVars_compl hcov J
  have h2 := card_scaleTerminals_le_freeVars (W := W) (S := J) θ
  have h3 := card_scaleTerminals_le_freeVars (W := W) (S := Jᶜ) θ
  omega

/-- **`|∂J| ≤ 5n/13`.** On a host with injective scopes and all degrees `4`,
`L_J, L_{Jᶜ} ≥ 13` give `13|∂J| ≤ 5n`. -/
theorem thirteen_mul_boundary_le (hW : ∀ j, Function.Injective (W j))
    (hdeg : ∀ v, varDegree W v = 4) {J : Finset (Fin m)} (hLJ : (13 : ℕ∞) ≤ Lside W J)
    (hLJc : (13 : ℕ∞) ≤ Lside W Jᶜ) :
    13 * (boundary W J).card ≤ 5 * n := by
  have h1 := theoremA_corrected hW hdeg hLJ hLJc
  have h2 := card_scaleTerminals_le hdeg J 5
  omega

/-- **The peeling cap.** On a nonempty host with injective scopes and all degrees `4`, if
`d_J, d_{Jᶜ} > k` (two-sided (K_peel)) with `k ≥ 12`, then `τ₅ ≥ 24k` and `39k ≤ n`: Lemma 1
gives `L_J, L_{Jᶜ} ≥ 13`, and the corrected Theorem A meets the counting bound
`|∂J| ≥ n/3 + 2k`. -/
theorem peeling_cap (hW : ∀ j, Function.Injective (W j)) (hdeg : ∀ v, varDegree W v = 4)
    (hn : 0 < n) {J : Finset (Fin m)} {k : ℕ} (hk : 12 ≤ k) (hJ : KPeel W J k)
    (hJc : KPeel W Jᶜ k) :
    24 * k ≤ (scaleTerminals W J 5).card + (scaleTerminals W Jᶜ 5).card ∧ 39 * k ≤ n := by
  have h13 : (13 : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) := by exact_mod_cast (by omega : 13 ≤ k + 1)
  have h1 := theoremA_corrected hW hdeg (h13.trans (lt_Lside_of_kPeel hJ))
    (h13.trans (lt_Lside_of_kPeel hJc))
  have h2 := counting_bound_kPeel hdeg hn hJ hJc
  have h3 := card_scaleTerminals_le hdeg J 5
  omega

/-- **Two-sided peeling caps `k`.** On a nonempty host with injective scopes and all degrees
`4`, `d_J, d_{Jᶜ} > k` forces `k ≤ max(11, ⌊n/39⌋)`. -/
theorem le_max_of_kPeel (hW : ∀ j, Function.Injective (W j)) (hdeg : ∀ v, varDegree W v = 4)
    (hn : 0 < n) {J : Finset (Fin m)} {k : ℕ} (hJ : KPeel W J k) (hJc : KPeel W Jᶜ k) :
    k ≤ max 11 (n / 39) := by
  rcases Nat.lt_or_ge k 12 with hk | hk
  · exact le_max_of_le_left (by omega)
  · exact le_max_of_le_right ((Nat.le_div_iff_mul_le (by norm_num)).2
      (by have := (peeling_cap hW hdeg hn hk hJ hJc).2; omega))

end Cap

end KUniform
