import BraunLinearMain

/-! # exp(Ω(n)) Res(⊕) bounds: random wirings and the MAJ5∘XOR₃ learner

* **`resLin_braun_random_lin`**: all but a `128K⁴/n + e·n·2^{−(d₀+1)}` fraction of the uniform
  `(n)₅^m` wirings satisfy `HardResLinBraun` with exponent `n / (128 Δ a² M²)`,
  `a = (1024 (5 d₀)²)²`.
* **`resLin_ext_braun_linear`**, **`resLin_ext_braun_expanding_lin`**,
  **`resLin_ext_braun_random_lin`**: the same for the learner's extended CNF of MAJ5∘XOR₃
  (15-wirings, `a = (4^15 (15 d₀)²)²`).
-/

set_option linter.unusedSectionVars false

namespace PCLower

open Finset HardHalf

variable {n m : ℕ}

open Classical in
/-- **exp(Ω(n / polylog)) for uniformly random wirings, unconditionally.** With the hypotheses
of `resLin_braun_random` on `Δ, s, d₀` and those of `resLin_braun_expanding_lin` on `M, h`,
all but a `128K⁴/n + e·n·2^{−(d₀+1)}` fraction of the `(n)₅^m` wirings satisfy
`HardResLinBraun` with exponent `n / (128 Δ a² M²)`, `a = (1024 (5 d₀)²)²`. -/
theorem resLin_braun_random_lin {Δ : ℝ} (hΔ : 1 ≤ Δ) (hm : (m : ℝ) ≤ Δ * n) (hm1 : 0 < m)
    (hn : 40 ≤ n) {s d₀ : ℕ} (hsn : 64 * Kc Δ ^ 4 * s ≤ n) (hd₀ : 20 * Real.exp 1 * Δ ≤ d₀ + 1)
    (M h : ℕ) (hM : 2 ≤ M) (hh : 2 ≤ h)
    (hhM : 1024 * Δ * (((1024 * (5 * d₀) ^ 2 : ℕ) : ℝ) ^ 2) ^ 2 * (1 + Real.log M) ≤
      ((h - 1 : ℕ) : ℝ))
    (hBM : ((72 * d₀ * (4 * h + 2) : ℕ) : ℝ) * n ≤
      64 * Δ * (((1024 * (5 * d₀) ^ 2 : ℕ) : ℝ) ^ 2) ^ 2 * M * s)
    (hnM : 64 * Δ * (((1024 * (5 * d₀) ^ 2 : ℕ) : ℝ) ^ 2) ^ 2 * M ^ 2 ≤ n)
    (hs : 360 * d₀ ≤ s) :
    ((univ.filter fun S : Wiring n m =>
        ¬ HardResLinBraun S (n / (128 * Δ * (((1024 * (5 * d₀) ^ 2 : ℕ) : ℝ) ^ 2) ^ 2 * M ^ 2))).card
        : ℝ) ≤
      (128 * Kc Δ ^ 4 / n + n * Real.exp 1 * (1 / 2) ^ (d₀ + 1)) * Fintype.card (Wiring n m) := by
  have hd₁ : 1 ≤ d₀ := by
    have h2 : (2 : ℝ) < d₀ + 1 := by
      have := Real.add_one_le_exp (1 : ℝ); nlinarith
    have : (1 : ℝ) < d₀ := by linarith
    exact_mod_cast this.le
  have hsn' : s ≤ n := by
    have hK : 1 ≤ Kc Δ ^ 4 := one_le_pow₀ (one_le_Kc hΔ)
    have hs0 : (0 : ℝ) ≤ s := by positivity
    have : (s : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hsub : (univ.filter fun S : Wiring n m =>
        ¬ HardResLinBraun S (n / (128 * Δ * (((1024 * (5 * d₀) ^ 2 : ℕ) : ℝ) ^ 2) ^ 2 * M ^ 2))) ⊆
      (univ.filter fun S : Wiring n m => ¬ Expands S s) ∪
        (univ.filter fun S : Wiring n m => ¬ HeavyOK S 1 d₀) := by
    intro S hS
    simp only [mem_filter, mem_univ, true_and, mem_union] at hS ⊢
    by_contra hc
    push Not at hc
    apply hS
    intro P hP y l hl hbot
    have hdeg : ∀ v, (univ.filter fun q : Fin m × Fin 5 => S q.1 q.2 = v).card ≤ d₀ := by
      intro v
      have := hc.2 {v} (by simp)
      have e : slots (k := 5) S {v} = univ.filter fun q : Fin m × Fin 5 => S q.1 q.2 = v := by
        ext q; simp [slots]
      rwa [e] at this
    exact resLin_braun_expanding_lin hP S hm1 hc.1 hd₁ hdeg hΔ hm M h hM hh hhM hBM hnM hs hsn'
      y hl hbot
  refine (Nat.cast_le.2 ((card_le_card hsub).trans (card_union_le _ _))).trans ?_
  push_cast
  have hE := card_not_expands_le hΔ hm (by omega) hsn
  have hH := card_not_heavy_le (m := m) hn (a := 1) (L := d₀) (by omega)
  have hT := heavy_term hΔ hm (by omega) (a := 1) (ℓ := d₀ + 1) (Λ := d₀ + 1) le_rfl (by omega)
    (by exact_mod_cast hd₀)
  simp only [Nat.cast_one, div_one, pow_one] at hT
  have hW : (0 : ℝ) ≤ Fintype.card (Wiring n m) := by positivity
  have hH' : ((univ.filter fun S : Wiring n m => ¬ HeavyOK S 1 d₀).card : ℝ) ≤
      n * Real.exp 1 * (1 / 2) ^ (d₀ + 1) * Fintype.card (Wiring n m) := by
    refine hH.trans ?_
    simp only [Nat.cast_one] at hT ⊢
    exact mul_le_mul_of_nonneg_right hT hW
  calc _ ≤ 128 * Kc Δ ^ 4 / n * Fintype.card (Wiring n m) +
        n * Real.exp 1 * (1 / 2) ^ (d₀ + 1) * Fintype.card (Wiring n m) := add_le_add hE hH'
    _ = _ := by ring

end PCLower

namespace MajXor

open Finset HardHalf PCLower

variable {n m : ℕ}

/-- **The learner's extended CNF with linear-size density.** Hypotheses of
`resLin_ext_braun_expanding` with `k` replaced by `k' = k − w` in the Braun conditions and
`z = ρ² k / n ≤ 1/4`, `64 m z² ≤ w + 1` (`ρ = 4^15 (15 d₀)²`). Then
`exp((h−1)k'²/n) ≤ 2 C(k,w) (3·size + 32m)`. -/
theorem resLin_ext_braun_linear (S : WiringK (5 * 3) n m) (hm : 0 < m) {s d₀ : ℕ}
    (hexp : ∀ T : Finset (Fin m), T.card ≤ s → (55 / 4 : ℝ) * T.card ≤ (nbhdK S T).card)
    (hd₀ : 1 ≤ d₀)
    (hdeg : ∀ v, (univ.filter fun q : Fin m × Fin (5 * 3) => S q.1 q.2 = v).card ≤ d₀)
    (h k w : ℕ) (hh : 1 ≤ h) (hk : 1 ≤ k - w) (hwk : w ≤ k)
    (hB : 1092 * d₀ * ((k - w) * (max (2 * h + 5) (4 * h + 1) + 1)) ≤ s) (hs : 16380 * d₀ ≤ s)
    (hhk : h * (k - w + 1) + 1 ≤ n) (hkn : k ≤ n)
    (hz : ((4 ^ 15 * (15 * d₀) ^ 2 : ℕ) : ℝ) ^ 2 * ((k : ℝ) / n) ≤ 1 / 4)
    (hE : 64 * m * ((((4 ^ 15 * (15 * d₀) ^ 2 : ℕ) : ℝ) ^ 2 * ((k : ℝ) / n)) ^ 2) ≤ w + 1)
    (y : Fin m → Bool) {l : List (LinClause (n + m * 5))} (hl : ResLin (extCNF 3 S y) l)
    (hbot : (∅ : LinClause (n + m * 5)) ∈ l) :
    Real.exp (((h - 1 : ℕ) : ℝ) * (k - w : ℕ) ^ 2 / n) ≤
      2 * k.choose w * (3 * l.length + 32 * m) := by
  classical
  have hP2 : Stifled2 (5 * 3) (majXor 3) := stifled2_majXor (by norm_num)
  have hn : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (CanonIdx maj5 y) := by
    obtain ⟨z, hz⟩ := forcing3_maj5 {0, 1, 2} (by decide) (!y ⟨0, hm⟩)
    exact ⟨⟨(⟨0, hm⟩, z), by rw [hz z fun _ _ => rfl]; cases y ⟨0, hm⟩ <;> decide⟩⟩
  have hexp' : ∀ T : Finset (Fin m), T.card ≤ s →
      (((5 * 3 : ℕ) : ℝ) - 1 - 1 / 4) * T.card ≤ (nbhdK S T).card := by
    intro T hT; have := hexp T hT; norm_num at this ⊢; linarith
  set G := gFrame (majXor 3) S y
  set k' := k - w
  have hnb : ∀ X : Finset (Fin n), d₀ * X.card * 1092 ≤ s →
      2 * ((G.nb X).card : ℝ) ≤ (1 - 2 * (1 / 4)) / 3 * s := by
    intro X hX
    have h1 := nb_card_le (majXor 3) S y X
    have h2 := slots_card_le S hdeg X
    have hC : (5 * 3 - 1).choose 2 = 91 := by decide
    rw [hC] at h1
    have : 2 * (G.nb X).card * 6 ≤ s := by nlinarith
    have : (2 * (G.nb X).card * 6 : ℝ) ≤ s := by exact_mod_cast this
    linarith
  have hD : ∀ X : Finset (Fin n), X.card ≤ k' * (max (2 * h + 5) (4 * h + 1) + 1) →
      2 * ((G.nb X).card : ℝ) ≤ (1 - 2 * (1 / 4)) / 3 * s := fun X hX =>
    hnb X (le_trans (le_of_le_of_eq (Nat.mul_le_mul_right 1092 (Nat.mul_le_mul_left d₀ hX))
      (by ring)) hB)
  have hvars : ∀ j, 2 * ((G.nb (G.vars j)).card : ℝ) ≤ (1 - 2 * (1 / 4)) / 3 * s := by
    intro j
    refine hnb _ ?_
    have : (G.vars j).card ≤ 15 :=
      card_image_le.trans (le_of_eq (by rw [card_univ, Fintype.card_fin]))
    calc d₀ * (G.vars j).card * 1092 ≤ d₀ * 15 * 1092 := by gcongr
      _ ≤ s := by omega
  set Good := (powersetCard k' (univ : Finset (Fin n))).filter fun t => G.Sup s t = ∅
  have hGk : ∀ t ∈ Good, t.card ≤ k' := fun t ht =>
    (mem_powersetCard.1 (mem_filter.1 ht).1).2.le
  have hGs : ∀ t ∈ Good, G.Sup s t = ∅ := fun t ht => (mem_filter.1 ht).2
  obtain ⟨C, ⟨dag⟩, finish, hfin⟩ := resLin_ext_pullback S y hl hbot
  have hbraun := braun_mn_bound G (δ := (1 - 2 * (1 / 4)) / 3) (by norm_num) (by omega)
    (fun T hT => bd_card_ge (majXor 3) S y (by norm_num) hP2 T (hexp' T hT)) h k' 5 hh hk hD
    hvars _ (extA_hAx S y) (extInit S y) C dag finish hfin (extA S y) (extA_card S y)
    (extInit_cover S y) (fun q => ⟨q, rfl⟩) Good hGk hGs
  simp only [Fintype.card_fin] at hbraun
  have e : (5 * 3 * d₀) = 15 * d₀ := by ring
  have hgood := card_good_ge (ar := 5 * 3) (majXor 3) S y (by norm_num) hP2 hexp'
    (card_nbrs_le S hdeg) (Dg := 5 * 3 * d₀) (by omega) hn k w hwk hkn
    (by rw [e]; exact hz) (by rw [e]; exact hE)
  have hfin := exp_bound_of_good' hh hk hhk (B := k.choose w) hgood hbraun
  have hJ : Fintype.card (CanonIdx maj5 y) ≤ 32 * m := card_canonIdx_le maj5 y
  have : ((3 * l.length + Fintype.card (CanonIdx maj5 y) : ℕ) : ℝ) ≤ 3 * l.length + 32 * m := by
    have : 3 * l.length + Fintype.card (CanonIdx maj5 y) ≤ 3 * l.length + 32 * m := by omega
    exact_mod_cast this
  have hB0 : (0 : ℝ) ≤ 2 * k.choose w := by positivity
  calc _ ≤ 2 * (k.choose w : ℝ) * ((3 * l.length + Fintype.card (CanonIdx maj5 y) : ℕ) : ℝ) := by
        exact_mod_cast hfin
    _ ≤ _ := mul_le_mul_of_nonneg_left this hB0

/-- **exp(Ω(n)) for the MAJ5∘XOR₃ learner on bounded-degree expanding 15-wirings.** With
`a = (4^15 (15 d₀)²)²`, naturals `M, h ≥ 2` with `h − 1 ≥ 1024 Δ a² (1 + ln M)` and
`1092 d₀ (4h+2) n ≤ 64 Δ a² M s`, `16380 d₀ ≤ s ≤ n`, `n ≥ 64 Δ a² M²` and `m ≤ Δ n`: every
Res(⊕) refutation of the learner's extended CNF has `exp(n / (128 Δ a² M²)) ≤ 2(3·size + 32m)`. -/
theorem resLin_ext_braun_expanding_lin (S : WiringK (5 * 3) n m) (hm : 0 < m) {s d₀ : ℕ}
    (hexp : ∀ T : Finset (Fin m), T.card ≤ s → (55 / 4 : ℝ) * T.card ≤ (nbhdK S T).card)
    (hd₀ : 1 ≤ d₀)
    (hdeg : ∀ v, (univ.filter fun q : Fin m × Fin (5 * 3) => S q.1 q.2 = v).card ≤ d₀)
    {Δ : ℝ} (hΔ : 1 ≤ Δ) (hmΔ : (m : ℝ) ≤ Δ * n) (M h : ℕ) (hM : 2 ≤ M) (hh : 2 ≤ h)
    (hhM : 1024 * Δ * (((4 ^ 15 * (15 * d₀) ^ 2 : ℕ) : ℝ) ^ 2) ^ 2 * (1 + Real.log M) ≤
      ((h - 1 : ℕ) : ℝ))
    (hBM : ((1092 * d₀ * (4 * h + 2) : ℕ) : ℝ) * n ≤
      64 * Δ * (((4 ^ 15 * (15 * d₀) ^ 2 : ℕ) : ℝ) ^ 2) ^ 2 * M * s)
    (hnM : 64 * Δ * (((4 ^ 15 * (15 * d₀) ^ 2 : ℕ) : ℝ) ^ 2) ^ 2 * M ^ 2 ≤ n)
    (hs : 16380 * d₀ ≤ s) (hsn : s ≤ n)
    (y : Fin m → Bool) {l : List (LinClause (n + m * 5))} (hl : ResLin (extCNF 3 S y) l)
    (hbot : (∅ : LinClause (n + m * 5)) ∈ l) :
    Real.exp (n / (128 * Δ * (((4 ^ 15 * (15 * d₀) ^ 2 : ℕ) : ℝ) ^ 2) ^ 2 * M ^ 2)) ≤
      2 * (3 * l.length + 32 * m) := by
  have ha : (1 : ℝ) ≤ ((4 ^ 15 * (15 * d₀) ^ 2 : ℕ) : ℝ) ^ 2 := by
    have : 1 ≤ 4 ^ 15 * (15 * d₀) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
    exact one_le_pow₀ (by exact_mod_cast this)
  obtain ⟨w, hw1, hwk, hk', hB, hhk, hkn, hz, hE, hX⟩ :=
    lin_params ha hΔ hM hh (by norm_num : 1 ≤ 1092) hd₀ hmΔ hhM hBM hnM hsn
  have hmain := resLin_ext_braun_linear S hm hexp hd₀ hdeg h (M * w) w (by omega) hk' hwk
    hB hs hhk hkn hz hE y hl hbot
  exact exp_pay hw1 hmain hX

open Classical in
/-- **exp(Ω(n / polylog)) for the MAJ5∘XOR₃ learner on uniformly random 15-wirings.** With the
hypotheses of `resLin_ext_braun_random` on `Δ, s, d₀` and those of
`resLin_ext_braun_expanding_lin` on `M, h`: all but a `448K₁₅⁴/n + e·n·2^{−(d₀+1)}` fraction of
the `(n)₁₅^m` wirings have, for every `y`, every Res(⊕) refutation of the extended CNF of size
with `exp(n / (128 Δ a² M²)) ≤ 2(3·size + 32m)`, `a = (4^15 (15 d₀)²)²`. -/
theorem resLin_ext_braun_random_lin {Δ : ℝ} (hΔ : 1 ≤ Δ) (hm : (m : ℝ) ≤ Δ * n) (hm1 : 0 < m)
    (hn : 350 ≤ n) {s d₀ : ℕ} (hsn : 224 * K15 Δ ^ 4 * s ≤ n) (hd₀ : 60 * Real.exp 1 * Δ ≤ d₀ + 1)
    (M h : ℕ) (hM : 2 ≤ M) (hh : 2 ≤ h)
    (hhM : 1024 * Δ * (((4 ^ 15 * (15 * d₀) ^ 2 : ℕ) : ℝ) ^ 2) ^ 2 * (1 + Real.log M) ≤
      ((h - 1 : ℕ) : ℝ))
    (hBM : ((1092 * d₀ * (4 * h + 2) : ℕ) : ℝ) * n ≤
      64 * Δ * (((4 ^ 15 * (15 * d₀) ^ 2 : ℕ) : ℝ) ^ 2) ^ 2 * M * s)
    (hnM : 64 * Δ * (((4 ^ 15 * (15 * d₀) ^ 2 : ℕ) : ℝ) ^ 2) ^ 2 * M ^ 2 ≤ n)
    (hs : 16380 * d₀ ≤ s) :
    ((univ.filter fun S : W15 n m => ¬ ∀ (y : Fin m → Bool) (l : List (LinClause (n + m * 5))),
        ResLin (extCNF 3 S y) l → (∅ : LinClause (n + m * 5)) ∈ l →
          Real.exp (n / (128 * Δ * (((4 ^ 15 * (15 * d₀) ^ 2 : ℕ) : ℝ) ^ 2) ^ 2 * M ^ 2)) ≤
            2 * (3 * l.length + 32 * m)).card : ℝ) ≤
      (448 * K15 Δ ^ 4 / n + n * Real.exp 1 * (1 / 2) ^ (d₀ + 1)) * Fintype.card (W15 n m) := by
  have hd₁ : 1 ≤ d₀ := by
    have h2 : (2 : ℝ) < d₀ + 1 := by
      have := Real.add_one_le_exp (1 : ℝ); nlinarith
    have : (1 : ℝ) < d₀ := by linarith
    exact_mod_cast this.le
  have hsn' : s ≤ n := by
    have hK : 1 ≤ K15 Δ ^ 4 := one_le_pow₀ (one_le_K15 hΔ)
    have hs0 : (0 : ℝ) ≤ s := by positivity
    have : (s : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hsub : (univ.filter fun S : W15 n m => ¬ ∀ (y : Fin m → Bool)
        (l : List (LinClause (n + m * 5))), ResLin (extCNF 3 S y) l →
          (∅ : LinClause (n + m * 5)) ∈ l →
          Real.exp (n / (128 * Δ * (((4 ^ 15 * (15 * d₀) ^ 2 : ℕ) : ℝ) ^ 2) ^ 2 * M ^ 2)) ≤
            2 * (3 * l.length + 32 * m)) ⊆
      (univ.filter fun S : W15 n m => ¬ Expands15 S s) ∪
        (univ.filter fun S : W15 n m => ¬ HeavyOK15 S 1 d₀) := by
    intro S hS
    simp only [mem_filter, mem_univ, true_and, mem_union] at hS ⊢
    by_contra hc
    push Not at hc
    apply hS
    intro y l hl hbot
    have hdeg : ∀ v, (univ.filter fun q : Fin m × Fin 15 => S q.1 q.2 = v).card ≤ d₀ := by
      intro v
      have := hc.2 {v} (by simp)
      have e : slots (k := 15) S {v} = univ.filter fun q : Fin m × Fin 15 => S q.1 q.2 = v := by
        ext q; simp [slots]
      rwa [e] at this
    have hexp : ∀ T : Finset (Fin m), T.card ≤ s → (55 / 4 : ℝ) * T.card ≤ (nbhdK S T).card := by
      intro T hT; have := expands15_hexp hc.1 T hT; norm_num at this ⊢; linarith
    exact resLin_ext_braun_expanding_lin S hm1 hexp hd₁ hdeg hΔ hm M h hM hh hhM hBM hnM hs hsn'
      y hl hbot
  refine (Nat.cast_le.2 ((card_le_card hsub).trans (card_union_le _ _))).trans ?_
  push_cast
  have hE := card_not_expands15_le hΔ hm (by omega) hsn
  have hH := card_not_heavy15_le (m := m) hn (a := 1) (L := d₀) (by omega)
  have hT := heavy_term15 hΔ hm (by omega) (a := 1) (ℓ := d₀ + 1) (Λ := d₀ + 1) le_rfl (by omega)
    (by exact_mod_cast hd₀)
  simp only [Nat.cast_one, div_one, pow_one] at hT
  have hW : (0 : ℝ) ≤ Fintype.card (W15 n m) := by positivity
  have hH' : ((univ.filter fun S : W15 n m => ¬ HeavyOK15 S 1 d₀).card : ℝ) ≤
      n * Real.exp 1 * (1 / 2) ^ (d₀ + 1) * Fintype.card (W15 n m) := by
    refine hH.trans ?_
    simp only [Nat.cast_one] at hT ⊢
    exact mul_le_mul_of_nonneg_right hT hW
  calc _ ≤ 448 * K15 Δ ^ 4 / n * Fintype.card (W15 n m) +
        n * Real.exp 1 * (1 / 2) ^ (d₀ + 1) * Fintype.card (W15 n m) := add_le_add hE hH'
    _ = _ := by ring

end MajXor
