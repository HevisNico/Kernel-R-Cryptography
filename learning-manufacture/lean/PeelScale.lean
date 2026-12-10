import PeelCap

/-! # Theorem A′: the multiscale bound on the boundary and the peeling bound

This file machine-checks KX's Theorem A′, its multiscale form and the peeling bounds that follow
from them. KX derived them on paper from LK's lemmas of `KUniform.lean` (the closing costs, the
terminals, Lemma 1 `lt_Lside_of_kPeel`, Lemma 3 on both sides `boundary_bound`,
`boundary_bound_three`, the counting bound `counting_bound_kPeel`) and from LK2's decomposition
`τ(5) = τ(3) + τ₅` of `PeelCap.lean` (R7's correction of KP's Theorem A), which are used here as
they stand. Formalised by LK3.

Setting. As in `PeelCap.lean` (namespace `KUniform`): a host with `m` constraints over `n`
variables and scopes `W : Fin m → Fin 3 → Fin n`, injective (`hW`), every variable of degree `4`
(`hdeg`), and a cut `J` with sides `S ∈ {J, Jᶜ}`. For a free variable `v` of `S` and a constraint
`j ∋ v`, `c(v, j) = closeCost W S v j` and `s(v, j) = sideSum W (closeCost W S) v j`. `τ(θ)`
counts the terminals at the threshold `θ` (`terminals W S θ`: the free variables with
`s(v, j) < θ` at some `j ∋ v`) and `τ_θ` the terminals of scale `θ` (`scaleTerminals W S θ`:
`θ ≤ 2c(v, j) < 2θ` at some `j ∋ v`), both summed over the two sides; `X = |∂J| − n/3`. The
dyadic thresholds are `θ_i = 2^{i+1} + 1` (`3, 5, 9, 17, …`, with `⌈θ_{i+1}/2⌉ = θ_i`), and
`M_i = 2 · 3^{i+1} − 1` (`5, 17, 53, …`).

Main results
1. The terminals at `θ` and at `⌈θ/2⌉`. `exists_bad_of_terminal_half` : Lemma 2 at the threshold
   `h`: if `L_S ≥ θ + h − 1`, a terminal at `h` has a constraint `j_b` with `s(v, j_b) < h` and
   `c(v, j_b) ≥ θ`, and `c(v, j) < h` at the others. `notMem_scaleTerminals_of_terminal`
   (disjointness, `2h ≤ θ + 1`), `mem_scaleTerminals_of_not_terminal` (cover, degrees `≥ 2`,
   `θ ≤ 2h`), `scaleTerminals_eq_sdiff` : for `h = ⌈θ/2⌉` (`θ ≤ 2h ≤ θ + 1`), the terminals of
   scale `θ` are the terminals at `θ` that are not terminals at `h`; `card_terminals_eq_add` :
   `τ_S(θ) = τ_S(⌈θ/2⌉) + τ_{S,θ}` on each side. LK2's `θ = 5` results are the case `h = 3`.
2. Theorem A′ (KX). `card_terminals_add_le` : `τ(θ) + |∂J| ≤ n` (terminals are free).
   `terminals_five_bound` : under `L_J, L_{Jᶜ} ≥ 13`, `τ(3) ≥ 4X`, `τ₅ ≥ 4X + 2τ(3)` and
   `τ(5) ≥ 16X`. `theoremA_prime` : `L_J, L_{Jᶜ} ≥ 13` give `51|∂J| ≤ 19n`.
3. The multiscale bound (KX). `scale_step` : if `θ ≥ 3`, `h = ⌈θ/2⌉` and
   `L_J, L_{Jᶜ} ≥ 3θ − 2`, then `τ(θ) ≥ 4X + 3τ(h)`. `multiscale_terminals` : if
   `L_J, L_{Jᶜ} ≥ 3θ_i − 2 = 3 · 2^{i+1} + 1`, then `τ(θ_i) ≥ 2(3^{i+1} − 1)X`.
   `multiscale_boundary_le` : under the same hypothesis, `3M_i|∂J| ≤ (M_i + 2)n`, i.e.
   `|∂J| ≤ n/3 + 2n/(3M_i)` (`i = 0, 1, 2`: `15|∂J| ≤ 7n`, `51|∂J| ≤ 19n`, `159|∂J| ≤ 55n`).
4. The peeling bounds (KX). On a nonempty such host with two-sided (K_peel) `d_J, d_{Jᶜ} > k`:
   `fiftyone_mul_le_of_kPeel` : `k ≥ 12` gives `51k ≤ n`; `not_kPeel_twelve` : so on hosts with
   `0 < n < 612` two-sided (K_peel) at `k = 12` is impossible (Corollary A for small hosts);
   `le_max_fiftyone_of_kPeel` : `k ≤ max(11, ⌊n/51⌋)`. `multiscale_peeling` :
   `k ≥ 3 · 2^{i+1}` gives `3kM_i ≤ n`; `le_n_of_kPeel_twelve` (`k = 12`, `n ≥ 612`),
   `le_n_of_kPeel_twentyFour` (`k = 24`, `n ≥ 3816`); `kPeel_log_bound` : `k ≥ 6` gives
   `k · 3^{⌊log₂⌊k/3⌋⌋ + 1} ≤ n`.

Comparison with the paper. KX's key step `τ_θ ≤ τ(θ) − τ(⌈θ/2⌉)` (under `L ≥ 3θ − 2`) is proved
as an identity (`card_terminals_eq_add`); the inequality only needs injective scopes and
`L_S ≥ θ + ⌈θ/2⌉ − 1` (disjointness), the identity also degrees `≥ 2` (cover). KX's base
`a_2 = τ(2) = 0` is not needed: the base `θ_0 = 3` is `boundary_bound_three`, which only uses
`τ_3 ≤ τ(3)`. The bounds are stated in `ℕ`, multiplied through by `3`, and hold whatever the sign
of `X`: `τ(θ) ≥ cX` as `c · 3|∂J| ≤ 3τ(θ) + c · n`, `|∂J| ≤ 19n/51` as `51|∂J| ≤ 19n`. KX's
arithmetic is correct: at `k = 12`, `X ≥ 24`, `τ(3) ≥ 96`, `τ₅ ≥ 288`, `τ(5) ≥ 384` and
`τ(5) ≤ 2n/3 − X` give `n ≥ 612`; in general `17X ≤ 2n/3` and `X ≥ 2k` give `51k ≤ n`, and
`M_i X ≤ 2n/3` gives `3kM_i ≤ n`. Theorem A′ improves R7's `13|∂J| ≤ 5n`
(`thirteen_mul_boundary_le`, `5/13 ≈ 0.385`, here `19/51 ≈ 0.373`) and the peeling cap from
`39k ≤ n` (`peeling_cap`) to `51k ≤ n`. Sanity check (not formalised): LK's counterexample to
KP's Theorem A (`n = 2919N/4`, `3|∂J| = n + 3N/4`, `L_J = 13`) has `X = N/4` and `τ(5) = 13N`
(the `N`, `3N`, `9N` free variables of side `J` with `s₁ = 2, 3, 4`), so it meets
`τ(5) ≥ 16X = 4N` and `51|∂J| ≤ 19n`.

Not formalised. Corollary A (KP: `min(d_J, d_{Jᶜ}) ≤ 12` on every 4-regular host) is open for
`n ≥ 612`, and so is the range `k ≤ 11` of the peeling bounds. KX's asymptotic form
`k = O(n^{log 2 / log 6})` is only given through its explicit form `kPeel_log_bound`, without
real exponents. `τ(2) = 0` (closing costs are `≥ 1` with injective scopes) is not proved. Theorem
B, Theorem C and Corollary B′ are not formalised.
-/

namespace KUniform

open Finset GadgetCurriculum

section ENatHalf

/-- In `ℕ∞`: `a + b ≥ θ + h − 1` and `b < h` give `a ≥ θ`. -/
theorem enat_le_of_le_add_pred {θ h : ℕ} {a b : ℕ∞} (hab : ((θ + h - 1 : ℕ) : ℕ∞) ≤ a + b)
    (hb : b < h) : (θ : ℕ∞) ≤ a := by
  induction a using ENat.recTopCoe with
  | top => exact le_top
  | coe a =>
    induction b using ENat.recTopCoe with
    | top => exact absurd hb (not_lt.2 le_top)
    | coe b =>
      rw [← ENat.natCast_add, ENat.natCast_le_natCast] at hab
      rw [ENat.natCast_lt_natCast] at hb
      exact ENat.natCast_le_natCast.2 (by omega)

/-- In `ℕ∞`: `x < h` and `2h ≤ θ + 1` give `2x < θ`. -/
theorem enat_two_mul_lt_of_lt {θ h : ℕ} (hh : 2 * h ≤ θ + 1) {x : ℕ∞} (hx : x < h) :
    2 * x < θ := by
  induction x using ENat.recTopCoe with
  | top => exact absurd hx (not_lt.2 le_top)
  | coe x =>
    rw [ENat.natCast_lt_natCast] at hx
    have e : (2 : ℕ∞) * x = ((2 * x : ℕ) : ℕ∞) := by push_cast; rfl
    rw [e, ENat.natCast_lt_natCast]
    omega

/-- In `ℕ∞`: `x ≥ h` and `θ ≤ 2h` give `θ ≤ 2x`. -/
theorem enat_le_two_mul_of_le {θ h : ℕ} (hh : θ ≤ 2 * h) {x : ℕ∞} (hx : (h : ℕ∞) ≤ x) :
    (θ : ℕ∞) ≤ 2 * x := by
  induction x using ENat.recTopCoe with
  | top => simp
  | coe x =>
    rw [ENat.natCast_le_natCast] at hx
    have e : (2 : ℕ∞) * x = ((2 * x : ℕ) : ℕ∞) := by push_cast; rfl
    rw [e, ENat.natCast_le_natCast]
    omega

end ENatHalf

/-! ## The terminals at `θ` and at `⌈θ/2⌉` -/

section Half

variable {n m : ℕ} {W : Fin m → Fin 3 → Fin n} {S : Finset (Fin m)} {θ h : ℕ}

/-- **Lemma 2 at the threshold `h`.** If `L_S ≥ θ + h − 1`, a terminal `v` at the threshold `h`
has a constraint `j_b ∋ v` with `s(v, j_b) < h` and `c(v, j_b) ≥ θ`, and `c(v, j) < h` at its
other constraints. LK2's `exists_bad_of_terminal_three` is the case `h = 3`. -/
theorem exists_bad_of_terminal_half (hW : ∀ j, Function.Injective (W j))
    (hL : ∀ j ∈ S, ((θ + h - 1 : ℕ) : ℕ∞) ≤ cost W S j) {v : Fin n}
    (hv : v ∈ terminals W S h) :
    ∃ jb, (∃ r, W jb r = v) ∧ sideSum W (closeCost W S) v jb < h ∧
      (θ : ℕ∞) ≤ closeCost W S v jb ∧
      ∀ j, (∃ r, W j r = v) → j ≠ jb → closeCost W S v j < h := by
  obtain ⟨hvF, hnc⟩ := mem_filter.1 hv
  simp only [IsCore, not_forall, not_le] at hnc
  obtain ⟨jb, ⟨r₀, hr₀⟩, hs⟩ := hnc
  have hjb : jb ∈ S := mem_of_mem_freeVars hvF ⟨r₀, hr₀⟩
  have hc := hL jb hjb
  rw [cost_eq_add (hW jb) r₀, hr₀] at hc
  refine ⟨jb, ⟨r₀, hr₀⟩, hs, enat_le_of_le_add_pred hc hs, fun j hj hne => ?_⟩
  exact (closeCost_le_sideSum (mem_freeVars.1 hvF).2 hjb (Ne.symm hne) ⟨r₀, hr₀⟩).trans_lt hs

/-- **Disjointness.** If `2h ≤ θ + 1` and `L_S ≥ θ + h − 1`, a terminal at the threshold `h` is
not a terminal of scale `θ`: its closing costs are `≥ θ` (at `j_b`) or `≤ h − 1 < θ/2`. -/
theorem notMem_scaleTerminals_of_terminal (hW : ∀ j, Function.Injective (W j))
    (hh : 2 * h ≤ θ + 1) (hL : ∀ j ∈ S, ((θ + h - 1 : ℕ) : ℕ∞) ≤ cost W S j) {v : Fin n}
    (hv : v ∈ terminals W S h) : v ∉ scaleTerminals W S θ := by
  obtain ⟨jb, -, -, hθ, hlt⟩ := exists_bad_of_terminal_half hW hL hv
  intro hs
  obtain ⟨j, hj, hcθ, h2c⟩ := (mem_filter.1 hs).2
  by_cases hne : j = jb
  · subst hne
    exact absurd hcθ (not_lt.2 hθ)
  · exact absurd h2c (not_le.2 (enat_two_mul_lt_of_lt hh (hlt j hj hne)))

/-- **Cover.** With all degrees `≥ 2` and `θ ≤ 2h`, a terminal at the threshold `θ` that is not
a terminal at `h` is a terminal of scale `θ`: at a constraint `j` other than one with
`s(v, j₀) < θ`, `h ≤ c(v, j) ≤ s(v, j₀) < θ`. -/
theorem mem_scaleTerminals_of_not_terminal (hdeg : ∀ v, 2 ≤ varDegree W v) (hh : θ ≤ 2 * h)
    {v : Fin n} (hvθ : v ∈ terminals W S θ) (hvh : v ∉ terminals W S h) :
    v ∈ scaleTerminals W S θ := by
  obtain ⟨hvF, hnc⟩ := mem_filter.1 hvθ
  have hcore : IsCore W S h v := by
    by_contra hc
    exact hvh (mem_filter.2 ⟨hvF, hc⟩)
  simp only [IsCore, not_forall, not_le] at hnc
  obtain ⟨j₀, hj₀, hs⟩ := hnc
  obtain ⟨j, hj, hne⟩ := exists_mem_ne (lt_of_lt_of_le one_lt_two (hdeg v)) j₀
  have hvj : ∃ r, W j r = v := (mem_filter.1 hj).2
  have hvb := (mem_freeVars.1 hvF).2
  have hup : closeCost W S v j < θ :=
    (closeCost_le_sideSum hvb (mem_of_mem_freeVars hvF hj₀) (Ne.symm hne) hj₀).trans_lt hs
  have hlo : (h : ℕ∞) ≤ closeCost W S v j :=
    le_closeCost hvb fun j' _ _ hvj' => hcore j' hvj'
  exact mem_filter.2 ⟨hvθ, j, hvj, hup, enat_le_two_mul_of_le hh hlo⟩

/-- **The terminals of scale `θ`** (KX's key step, as an identity). With injective scopes, all
degrees `≥ 2`, `θ ≤ 2h ≤ θ + 1` (i.e. `h = ⌈θ/2⌉`) and `L_S ≥ θ + h − 1`, the terminals of scale
`θ` are the terminals at the threshold `θ` that are not terminals at `h`. LK2's
`scaleTerminals_five_eq` is the case `θ = 5`, `h = 3`. -/
theorem scaleTerminals_eq_sdiff (hW : ∀ j, Function.Injective (W j))
    (hdeg : ∀ v, 2 ≤ varDegree W v) (hθh : θ ≤ 2 * h) (hhθ : 2 * h ≤ θ + 1)
    (hL : ∀ j ∈ S, ((θ + h - 1 : ℕ) : ℕ∞) ≤ cost W S j) :
    scaleTerminals W S θ = terminals W S θ \ terminals W S h := by
  ext v
  refine ⟨fun hv => mem_sdiff.2 ⟨(mem_filter.1 hv).1, fun hh =>
    notMem_scaleTerminals_of_terminal hW hhθ hL hh hv⟩, fun hv => ?_⟩
  exact mem_scaleTerminals_of_not_terminal hdeg hθh (mem_sdiff.1 hv).1 (mem_sdiff.1 hv).2

/-- **`τ(θ) = τ(⌈θ/2⌉) + τ_θ` on each side.** Under the hypotheses of `scaleTerminals_eq_sdiff`,
the terminals at the threshold `θ` are, disjointly, the terminals at `h` and the terminals of
scale `θ`. LK2's `card_terminals_five` is the case `θ = 5`, `h = 3`. -/
theorem card_terminals_eq_add (hW : ∀ j, Function.Injective (W j))
    (hdeg : ∀ v, 2 ≤ varDegree W v) (hθh : θ ≤ 2 * h) (hhθ : 2 * h ≤ θ + 1)
    (hL : ∀ j ∈ S, ((θ + h - 1 : ℕ) : ℕ∞) ≤ cost W S j) :
    (terminals W S θ).card = (terminals W S h).card + (scaleTerminals W S θ).card := by
  have hsub : terminals W S h ⊆ terminals W S θ := terminals_mono (by omega)
  rw [scaleTerminals_eq_sdiff hW hdeg hθh hhθ hL, card_sdiff_of_subset hsub]
  have := card_le_card hsub
  omega

end Half

/-! ## Theorem A′ and the multiscale bound -/

section Multiscale

variable {n m : ℕ} {W : Fin m → Fin 3 → Fin n}

/-- On a host where every variable has degree `4`, `τ(θ) ≤ |F_J| + |F_{Jᶜ}| = n − |∂J|` (the
terminals at the threshold `θ`, summed over the two sides). -/
theorem card_terminals_add_le (hdeg : ∀ v, varDegree W v = 4) (J : Finset (Fin m)) (θ : ℕ) :
    (terminals W J θ).card + (terminals W Jᶜ θ).card + (boundary W J).card ≤ n := by
  have hcov : ∀ v, ∃ j r, W j r = v := fun v => by
    have : 0 < varDegree W v := by rw [hdeg v]; norm_num
    obtain ⟨j, hj⟩ := card_pos.1 this
    exact ⟨j, (mem_filter.1 hj).2⟩
  have h1 := card_freeVars_add_card_freeVars_compl hcov J
  have h2 : (terminals W J θ).card ≤ (freeVars W J).card := card_le_card (filter_subset _ _)
  have h3 : (terminals W Jᶜ θ).card ≤ (freeVars W Jᶜ).card := card_le_card (filter_subset _ _)
  omega

/-- **KX's scale step.** On a host with injective scopes and all degrees `4`, if `θ ≥ 3`,
`θ ≤ 2h ≤ θ + 1` (i.e. `h = ⌈θ/2⌉`) and `L_J, L_{Jᶜ} ≥ 3θ − 2`, then
`12|∂J| + 9τ(h) ≤ 4n + 3τ(θ)`, i.e. `τ(θ) ≥ 4X + 3τ(h)` with `X = |∂J| − n/3` (terminals at the
two thresholds, summed over the two sides): `boundary_bound` at `θ` and `τ(θ) = τ(h) + τ_θ`. -/
theorem scale_step (hW : ∀ j, Function.Injective (W j)) (hdeg : ∀ v, varDegree W v = 4)
    {θ h : ℕ} (hθ : 3 ≤ θ) (hθh : θ ≤ 2 * h) (hhθ : 2 * h ≤ θ + 1) {J : Finset (Fin m)}
    (hLJ : ((3 * θ - 2 : ℕ) : ℕ∞) ≤ Lside W J) (hLJc : ((3 * θ - 2 : ℕ) : ℕ∞) ≤ Lside W Jᶜ) :
    12 * (boundary W J).card + 9 * ((terminals W J h).card + (terminals W Jᶜ h).card) ≤
      4 * n + 3 * ((terminals W J θ).card + (terminals W Jᶜ θ).card) := by
  have hdeg2 : ∀ v, 2 ≤ varDegree W v := fun v => by rw [hdeg v]; norm_num
  have hle : ((θ + h - 1 : ℕ) : ℕ∞) ≤ ((3 * θ - 2 : ℕ) : ℕ∞) :=
    ENat.natCast_le_natCast.2 (by omega)
  have e1 := card_terminals_eq_add hW hdeg2 hθh hhθ (le_iInf₂_iff.1 (hle.trans hLJ))
  have e2 := card_terminals_eq_add hW hdeg2 hθh hhθ (le_iInf₂_iff.1 (hle.trans hLJc))
  have hb := boundary_bound hW hdeg hθ hLJ hLJc
  omega

/-- **KX's chain at `θ = 3, 5`.** On a host with injective scopes and all degrees `4`, if
`L_J, L_{Jᶜ} ≥ 13`, then, with `X = |∂J| − n/3`: `τ(3) ≥ 4X` (`boundary_bound_three`),
`τ₅ ≥ 4X + 2τ(3)` and `τ(5) ≥ 16X`. -/
theorem terminals_five_bound (hW : ∀ j, Function.Injective (W j))
    (hdeg : ∀ v, varDegree W v = 4) {J : Finset (Fin m)} (hLJ : (13 : ℕ∞) ≤ Lside W J)
    (hLJc : (13 : ℕ∞) ≤ Lside W Jᶜ) :
    12 * (boundary W J).card ≤ 4 * n + 3 * ((terminals W J 3).card + (terminals W Jᶜ 3).card) ∧
      12 * (boundary W J).card + 6 * ((terminals W J 3).card + (terminals W Jᶜ 3).card) ≤
        4 * n + 3 * ((scaleTerminals W J 5).card + (scaleTerminals W Jᶜ 5).card) ∧
      48 * (boundary W J).card ≤
        16 * n + 3 * ((terminals W J 5).card + (terminals W Jᶜ 5).card) := by
  have h713 : (7 : ℕ∞) ≤ 13 := by norm_num
  have h7J := h713.trans hLJ
  have h7Jc := h713.trans hLJc
  have hdeg2 : ∀ v, 2 ≤ varDegree W v := fun v => by rw [hdeg v]; norm_num
  have h3 := boundary_bound_three hW hdeg h7J h7Jc
  have h5 := boundary_bound hW hdeg (θ := 5) (by norm_num) hLJ hLJc
  have e1 := card_terminals_five hW hdeg2 (le_iInf₂_iff.1 h7J)
  have e2 := card_terminals_five hW hdeg2 (le_iInf₂_iff.1 h7Jc)
  omega

/-- **Theorem A′** (KX). On a host with injective scopes and all degrees `4`,
`L_J, L_{Jᶜ} ≥ 13` give `51|∂J| ≤ 19n`, i.e. `|∂J| ≤ 19n/51`: `τ(5) ≥ 16X`
(`terminals_five_bound`) and `τ(5) ≤ n − |∂J| = 2n/3 − X` give `17X ≤ 2n/3`. This improves
R7's `13|∂J| ≤ 5n` (`thirteen_mul_boundary_le`). -/
theorem theoremA_prime (hW : ∀ j, Function.Injective (W j)) (hdeg : ∀ v, varDegree W v = 4)
    {J : Finset (Fin m)} (hLJ : (13 : ℕ∞) ≤ Lside W J) (hLJc : (13 : ℕ∞) ≤ Lside W Jᶜ) :
    51 * (boundary W J).card ≤ 19 * n := by
  have h := (terminals_five_bound hW hdeg hLJ hLJc).2.2
  have ht := card_terminals_add_le hdeg J 5
  omega

/-- **KX's induction along `θ_i = 2^{i+1} + 1`.** On a host with injective scopes and all degrees
`4`, if `L_J, L_{Jᶜ} ≥ 3θ_i − 2 = 3 · 2^{i+1} + 1`, then `τ(θ_i) ≥ 2(3^{i+1} − 1)X`, with
`X = |∂J| − n/3`, stated as `2(3^{i+1} − 1) · 3|∂J| ≤ 3τ(θ_i) + 2(3^{i+1} − 1) n`. The base
`i = 0` is `boundary_bound_three`; the step is `scale_step` at `θ_{i+1}`, with
`⌈θ_{i+1}/2⌉ = θ_i`. -/
theorem multiscale_terminals (hW : ∀ j, Function.Injective (W j))
    (hdeg : ∀ v, varDegree W v = 4) {J : Finset (Fin m)} (i : ℕ)
    (hLJ : ((3 * 2 ^ (i + 1) + 1 : ℕ) : ℕ∞) ≤ Lside W J)
    (hLJc : ((3 * 2 ^ (i + 1) + 1 : ℕ) : ℕ∞) ≤ Lside W Jᶜ) :
    (2 * 3 ^ (i + 1) - 2) * (3 * (boundary W J).card) ≤
      3 * ((terminals W J (2 ^ (i + 1) + 1)).card + (terminals W Jᶜ (2 ^ (i + 1) + 1)).card) +
        (2 * 3 ^ (i + 1) - 2) * n := by
  induction i with
  | zero =>
    have := boundary_bound_three hW hdeg hLJ hLJc
    norm_num
    omega
  | succ i ih =>
    have hp2 : 2 ^ (i + 1 + 1) = 2 * 2 ^ (i + 1) := by rw [pow_succ]; ring
    have hp3 : 3 ^ (i + 1 + 1) = 3 * 3 ^ (i + 1) := by rw [pow_succ]; ring
    have h1 : 1 ≤ 3 ^ (i + 1) := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 1 ≤ 2 ^ (i + 1) := Nat.one_le_pow _ _ (by norm_num)
    have hle : ((3 * 2 ^ (i + 1) + 1 : ℕ) : ℕ∞) ≤ ((3 * 2 ^ (i + 1 + 1) + 1 : ℕ) : ℕ∞) :=
      ENat.natCast_le_natCast.2 (by omega)
    have ih' := ih (hle.trans hLJ) (hle.trans hLJc)
    have e : 3 * (2 ^ (i + 1 + 1) + 1) - 2 = 3 * 2 ^ (i + 1 + 1) + 1 := by omega
    have hs := scale_step hW hdeg (θ := 2 ^ (i + 1 + 1) + 1) (h := 2 ^ (i + 1) + 1)
      (by omega) (by omega) (by omega) (J := J) (by rw [e]; exact hLJ) (by rw [e]; exact hLJc)
    have hc : 2 * 3 ^ (i + 1 + 1) - 2 = 3 * (2 * 3 ^ (i + 1) - 2) + 4 := by omega
    rw [hc]
    set c := 2 * 3 ^ (i + 1) - 2
    nlinarith

/-- **The multiscale bound** (KX). On a host with injective scopes and all degrees `4`, if
`L_J, L_{Jᶜ} ≥ 3 · 2^{i+1} + 1`, then `3M_i|∂J| ≤ (M_i + 2) n` with `M_i = 2 · 3^{i+1} − 1`,
i.e. `|∂J| ≤ n/3 + 2n/(3M_i)`: `τ(θ_i) ≥ (M_i − 1)X` (`multiscale_terminals`) and
`τ(θ_i) ≤ 2n/3 − X`. The cases `i = 0, 1, 2` read `15|∂J| ≤ 7n` (`L ≥ 7`), `51|∂J| ≤ 19n`
(`L ≥ 13`, `theoremA_prime`) and `159|∂J| ≤ 55n` (`L ≥ 25`). -/
theorem multiscale_boundary_le (hW : ∀ j, Function.Injective (W j))
    (hdeg : ∀ v, varDegree W v = 4) {J : Finset (Fin m)} (i : ℕ)
    (hLJ : ((3 * 2 ^ (i + 1) + 1 : ℕ) : ℕ∞) ≤ Lside W J)
    (hLJc : ((3 * 2 ^ (i + 1) + 1 : ℕ) : ℕ∞) ≤ Lside W Jᶜ) :
    3 * (2 * 3 ^ (i + 1) - 1) * (boundary W J).card ≤ (2 * 3 ^ (i + 1) + 1) * n := by
  have h := multiscale_terminals hW hdeg i hLJ hLJc
  have ht := card_terminals_add_le hdeg J (2 ^ (i + 1) + 1)
  have h1 : 1 ≤ 3 ^ (i + 1) := Nat.one_le_pow _ _ (by norm_num)
  have e1 : 2 * 3 ^ (i + 1) - 1 = (2 * 3 ^ (i + 1) - 2) + 1 := by omega
  have e2 : 2 * 3 ^ (i + 1) + 1 = (2 * 3 ^ (i + 1) - 2) + 3 := by omega
  rw [e1, e2]
  set c := 2 * 3 ^ (i + 1) - 2
  nlinarith

end Multiscale

/-! ## The peeling bound -/

section Peeling

variable {n m : ℕ} {W : Fin m → Fin 3 → Fin n}

/-- **Corollary A for small hosts, the linear form** (KX). On a nonempty host with injective
scopes and all degrees `4`, `d_J, d_{Jᶜ} > k` (two-sided (K_peel)) with `k ≥ 12` gives
`51k ≤ n`: Lemma 1 gives `L_J, L_{Jᶜ} ≥ 13`, and Theorem A′ meets the counting bound
`|∂J| ≥ n/3 + 2k`. -/
theorem fiftyone_mul_le_of_kPeel (hW : ∀ j, Function.Injective (W j))
    (hdeg : ∀ v, varDegree W v = 4) (hn : 0 < n) {J : Finset (Fin m)} {k : ℕ} (hk : 12 ≤ k)
    (hJ : KPeel W J k) (hJc : KPeel W Jᶜ k) : 51 * k ≤ n := by
  have h13 : (13 : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) := by exact_mod_cast (by omega : 13 ≤ k + 1)
  have h1 := theoremA_prime hW hdeg (h13.trans (lt_Lside_of_kPeel hJ))
    (h13.trans (lt_Lside_of_kPeel hJc))
  have h2 := counting_bound_kPeel hdeg hn hJ hJc
  omega

/-- **Corollary A for small hosts** (KX). On a host with injective scopes, all degrees `4` and
`0 < n < 612` variables, no cut has `d_J, d_{Jᶜ} ≥ 13` (two-sided (K_peel) at `k = 12`). -/
theorem not_kPeel_twelve (hW : ∀ j, Function.Injective (W j)) (hdeg : ∀ v, varDegree W v = 4)
    (hn : 0 < n) (hn' : n < 612) (J : Finset (Fin m)) : ¬ (KPeel W J 12 ∧ KPeel W Jᶜ 12) :=
  fun ⟨hJ, hJc⟩ => by
    have := fiftyone_mul_le_of_kPeel hW hdeg hn le_rfl hJ hJc
    omega

/-- **Two-sided peeling caps `k`** (KX). On a nonempty host with injective scopes and all degrees
`4`, `d_J, d_{Jᶜ} > k` forces `k ≤ max(11, ⌊n/51⌋)`. -/
theorem le_max_fiftyone_of_kPeel (hW : ∀ j, Function.Injective (W j))
    (hdeg : ∀ v, varDegree W v = 4) (hn : 0 < n) {J : Finset (Fin m)} {k : ℕ}
    (hJ : KPeel W J k) (hJc : KPeel W Jᶜ k) : k ≤ max 11 (n / 51) := by
  rcases Nat.lt_or_ge k 12 with hk | hk
  · exact le_max_of_le_left (by omega)
  · exact le_max_of_le_right ((Nat.le_div_iff_mul_le (by norm_num)).2
      (by have := fiftyone_mul_le_of_kPeel hW hdeg hn hk hJ hJc; omega))

/-- **The multiscale peeling bound** (KX). On a nonempty host with injective scopes and all
degrees `4`, `d_J, d_{Jᶜ} > k` with `k ≥ 3 · 2^{i+1}` forces `3kM_i ≤ n`, `M_i = 2 · 3^{i+1} − 1`:
Lemma 1 gives `L_J, L_{Jᶜ} ≥ 3 · 2^{i+1} + 1`, and `multiscale_boundary_le` meets the counting
bound `|∂J| ≥ n/3 + 2k`. -/
theorem multiscale_peeling (hW : ∀ j, Function.Injective (W j))
    (hdeg : ∀ v, varDegree W v = 4) (hn : 0 < n) {J : Finset (Fin m)} {k : ℕ} (i : ℕ)
    (hk : 3 * 2 ^ (i + 1) ≤ k) (hJ : KPeel W J k) (hJc : KPeel W Jᶜ k) :
    3 * k * (2 * 3 ^ (i + 1) - 1) ≤ n := by
  have hL : ((3 * 2 ^ (i + 1) + 1 : ℕ) : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) :=
    ENat.natCast_le_natCast.2 (by omega)
  have hB := multiscale_boundary_le hW hdeg i (hL.trans (lt_Lside_of_kPeel hJ))
    (hL.trans (lt_Lside_of_kPeel hJc))
  have hc := counting_bound_kPeel hdeg hn hJ hJc
  have h1 : 1 ≤ 3 ^ (i + 1) := Nat.one_le_pow _ _ (by norm_num)
  have e2 : 2 * 3 ^ (i + 1) + 1 = (2 * 3 ^ (i + 1) - 1) + 2 := by omega
  rw [e2] at hB
  set M := 2 * 3 ^ (i + 1) - 1
  have := Nat.mul_le_mul_left M hc
  nlinarith

/-- **`k = 12`** (KX). On a nonempty host with injective scopes and all degrees `4`,
`d_J, d_{Jᶜ} ≥ 13` forces `n ≥ 612` (`multiscale_peeling` at `i = 1`). -/
theorem le_n_of_kPeel_twelve (hW : ∀ j, Function.Injective (W j))
    (hdeg : ∀ v, varDegree W v = 4) (hn : 0 < n) {J : Finset (Fin m)} (hJ : KPeel W J 12)
    (hJc : KPeel W Jᶜ 12) : 612 ≤ n := by
  have := multiscale_peeling hW hdeg hn 1 (by norm_num) hJ hJc
  norm_num at this
  omega

/-- **`k = 24`** (KX). On a nonempty host with injective scopes and all degrees `4`,
`d_J, d_{Jᶜ} ≥ 25` forces `n ≥ 3816` (`multiscale_peeling` at `i = 2`). -/
theorem le_n_of_kPeel_twentyFour (hW : ∀ j, Function.Injective (W j))
    (hdeg : ∀ v, varDegree W v = 4) (hn : 0 < n) {J : Finset (Fin m)} (hJ : KPeel W J 24)
    (hJc : KPeel W Jᶜ 24) : 3816 ≤ n := by
  have := multiscale_peeling hW hdeg hn 2 (by norm_num) hJ hJc
  norm_num at this
  omega

/-- **The peeling bound at the best scale.** On a nonempty host with injective scopes and all
degrees `4`, `d_J, d_{Jᶜ} > k` with `k ≥ 6` forces `k · 3^{⌊log₂(k/3)⌋ + 1} ≤ n`
(`multiscale_peeling` at `i + 1 = ⌊log₂ ⌊k/3⌋⌋`, with `M_i ≥ 3^{i+1}`). -/
theorem kPeel_log_bound (hW : ∀ j, Function.Injective (W j)) (hdeg : ∀ v, varDegree W v = 4)
    (hn : 0 < n) {J : Finset (Fin m)} {k : ℕ} (hk : 6 ≤ k) (hJ : KPeel W J k)
    (hJc : KPeel W Jᶜ k) : k * 3 ^ (Nat.log 2 (k / 3) + 1) ≤ n := by
  have hk3 : 2 ≤ k / 3 := by omega
  have hl : 0 < Nat.log 2 (k / 3) := Nat.log_pos (by norm_num) hk3
  obtain ⟨i, hi⟩ : ∃ i, Nat.log 2 (k / 3) = i + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hl).symm⟩
  have hpow : 2 ^ (i + 1) ≤ k / 3 := hi ▸ Nat.pow_log_le_self 2 (by omega)
  have h := multiscale_peeling hW hdeg hn i (by omega) hJ hJc
  rw [hi, pow_succ]
  have h1 : 1 ≤ 3 ^ (i + 1) := Nat.one_le_pow _ _ (by norm_num)
  set p := 3 ^ (i + 1)
  have e : 2 * p - 1 = p + (p - 1) := by omega
  rw [e] at h
  nlinarith

end Peeling

end KUniform
