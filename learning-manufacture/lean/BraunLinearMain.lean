import BraunLinear

/-! # exp(Ω(n)) DAG-like Res(⊕) lower bounds, unconditionally

Braun's criterion (`BraunPort/`) + MN separation (`BraunSep`) + the linear-size density
`card_good_ge` (`BraunLinear`). No named hypothesis.

* **`resLin_braun_linear`**: on a 5-wiring with `Expands S s` and variable degree `≤ d₀`, for
  `w ≤ k`, `k' = k − w ≥ 1`, `h ≥ 1` with `72 d₀ k' (max(2h+5,4h+1)+1) ≤ s`, `360 d₀ ≤ s`,
  `h(k'+1)+1 ≤ n`, and (`ρ = 1024 (5d₀)²`, `z = ρ² k/n`) `z ≤ 1/4`, `64 m z² ≤ w + 1`:
  every Res(⊕) refutation of the canonical CNF has
  `exp((h−1)k'²/n) ≤ 2 C(k,w) (3·size + 32m)`.
* **`resLin_braun_expanding_lin`**: the explicit linear exponent `exp(c n)`.
* **`resLin_braun_random_lin`**, **`resLin_ext_braun_linear`**, **`resLin_ext_braun_random_lin`**:
  random wirings and the MAJ5∘XOR₃ learner's extended CNF.
-/

set_option linter.unusedSectionVars false

namespace PCLower

open Finset HardHalf

variable {n m : ℕ}

/-- The numerical end with the alteration loss: `C(n,k') ≤ 2 B |Good|` and
`|Good| ≤ Lc C(n−(h(k'+1)+1)+k', k')` give `exp((h−1)k'²/n) ≤ 2 B Lc`. -/
theorem exp_bound_of_good' {n k h G Lc B : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k)
    (hhk : h * (k + 1) + 1 ≤ n) (hGood : (n.choose k : ℝ) ≤ 2 * B * G)
    (hbraun : G ≤ Lc * (n - (h * (k + 1) + 1) + k).choose k) :
    Real.exp (((h - 1 : ℕ) : ℝ) * k ^ 2 / n) ≤ 2 * B * Lc := by
  have h1 : B * G ≤ (B * Lc) * (n - (h * (k + 1) + 1) + k).choose k := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ hbraun
  have := MajXor.exp_bound_of_good hh hk hhk (G := B * G) (by push_cast; linarith) h1
  push_cast at this; linarith

/-- **Unconditional Res(⊕) lower bound with linear-size density.** -/
theorem resLin_braun_linear {P : (Fin 5 → Bool) → Bool} (hP : Forcing3 P)
    (S : Wiring n m) (hm : 0 < m) {s d₀ : ℕ} (hexp : Expands S s) (hd₀ : 1 ≤ d₀)
    (hdeg : ∀ v, (univ.filter fun q : Fin m × Fin 5 => S q.1 q.2 = v).card ≤ d₀)
    (h k w : ℕ) (hh : 1 ≤ h) (hk : 1 ≤ k - w) (hwk : w ≤ k)
    (hB : 72 * d₀ * ((k - w) * (max (2 * h + 5) (4 * h + 1) + 1)) ≤ s) (hs : 360 * d₀ ≤ s)
    (hhk : h * (k - w + 1) + 1 ≤ n) (hkn : k ≤ n)
    (hz : ((1024 * (5 * d₀) ^ 2 : ℕ) : ℝ) ^ 2 * ((k : ℝ) / n) ≤ 1 / 4)
    (hE : 64 * m * ((((1024 * (5 * d₀) ^ 2 : ℕ) : ℝ) ^ 2 * ((k : ℝ) / n)) ^ 2) ≤ w + 1)
    (y : Fin m → Bool) {l : List (LinClause n)}
    (hl : ResLin (canonCNF (fun _ => P) (fun j k => S j k) y) l)
    (hbot : (∅ : LinClause n) ∈ l) :
    Real.exp (((h - 1 : ℕ) : ℝ) * (k - w : ℕ) ^ 2 / n) ≤
      2 * k.choose w * (3 * l.length + 32 * m) := by
  classical
  have hP2 := stifled2_of_forcing3 hP
  have hn : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (CanonIdx P y) := by
    obtain ⟨z, hz⟩ := hP {0, 1, 2} (by decide) (!y ⟨0, hm⟩)
    exact ⟨⟨(⟨0, hm⟩, z), by rw [hz z fun _ _ => rfl]; cases y ⟨0, hm⟩ <;> decide⟩⟩
  set G := gFrame P S y
  set k' := k - w
  have hnb : ∀ X : Finset (Fin n), d₀ * X.card * 72 ≤ s →
      2 * ((G.nb X).card : ℝ) ≤ (1 - 2 * (1 / 4)) / 3 * s := by
    intro X hX
    have h1 := nb_card_le P S y X
    have h2 := slots_card_le S hdeg X
    have hC : (5 - 1).choose 2 = 6 := by decide
    rw [hC] at h1
    have : 2 * (G.nb X).card * 6 ≤ s := by nlinarith
    have : (2 * (G.nb X).card * 6 : ℝ) ≤ s := by exact_mod_cast this
    linarith
  have hD : ∀ X : Finset (Fin n), X.card ≤ k' * (max (2 * h + 5) (4 * h + 1) + 1) →
      2 * ((G.nb X).card : ℝ) ≤ (1 - 2 * (1 / 4)) / 3 * s := fun X hX =>
    hnb X (by nlinarith)
  have hvars : ∀ j, 2 * ((G.nb (G.vars j)).card : ℝ) ≤ (1 - 2 * (1 / 4)) / 3 * s := by
    intro j
    refine hnb _ ?_
    have : (G.vars j).card ≤ 5 := card_image_le.trans (by simp)
    nlinarith
  set Good := (powersetCard k' (univ : Finset (Fin n))).filter fun t => G.Sup s t = ∅
  have hGk : ∀ t ∈ Good, t.card ≤ k' := fun t ht =>
    (mem_powersetCard.1 (mem_filter.1 ht).1).2.le
  have hGs : ∀ t ∈ Good, G.Sup s t = ∅ := fun t ht => (mem_filter.1 ht).2
  have hbraun := resLin_good_bound hP2 S y (by omega) (expands_hexp hexp) h k' hh hk hD hvars
    Good hGk hGs (by rwa [canonCNFk_eq]) hbot
  have hgood := card_good_ge (ar := 5) P S y (by norm_num) hP2 (expands_hexp hexp)
    (card_nbrs_le S hdeg) (Dg := 5 * d₀) (by omega) hn k w hwk hkn
    (by norm_num; push_cast at hz; exact hz) (by norm_num; push_cast at hE; exact hE)
  have hfin := exp_bound_of_good' hh hk hhk (B := k.choose w) hgood hbraun
  have hJ := card_canonIdx_le P y
  have : ((3 * l.length + Fintype.card (CanonIdx P y) : ℕ) : ℝ) ≤ 3 * l.length + 32 * m := by
    have : 3 * l.length + Fintype.card (CanonIdx P y) ≤ 3 * l.length + 32 * m := by omega
    exact_mod_cast this
  have hB0 : (0 : ℝ) ≤ 2 * k.choose w := by positivity
  calc _ ≤ 2 * (k.choose w : ℝ) * ((3 * l.length + Fintype.card (CanonIdx P y) : ℕ) : ℝ) := by
        exact_mod_cast hfin
    _ ≤ _ := mul_le_mul_of_nonneg_left this hB0

set_option maxHeartbeats 1000000 in
/-- **Parameters at linear size.** For constants `a, Δ ≥ 1`, naturals `M, h ≥ 2` with
`h − 1 ≥ 1024 Δ a² (1 + ln M)` and `c₁ d₀ (4h+2) n ≤ 64 Δ a² M s`, and `n ≥ 64 Δ a² M²`,
`w = ⌊n / (64 Δ a² M²)⌋` and `k = M w` satisfy all hypotheses of the linear bounds, and the
exponent left after paying for `C(k, w)` is at least `n / (128 Δ a² M²)`. -/
theorem lin_params {a Δ : ℝ} (ha : 1 ≤ a) (hΔ : 1 ≤ Δ) {M h c₁ d₀ s : ℕ}
    (hM : 2 ≤ M) (hh : 2 ≤ h) (hc₁ : 1 ≤ c₁) (hd₀ : 1 ≤ d₀) (hm : (m : ℝ) ≤ Δ * n)
    (hhM : 1024 * Δ * a ^ 2 * (1 + Real.log M) ≤ ((h - 1 : ℕ) : ℝ))
    (hBM : ((c₁ * d₀ * (4 * h + 2) : ℕ) : ℝ) * n ≤ 64 * Δ * a ^ 2 * M * s)
    (hnM : 64 * Δ * a ^ 2 * M ^ 2 ≤ n) (hsn : s ≤ n) :
    ∃ w : ℕ, 1 ≤ w ∧ w ≤ M * w ∧ 1 ≤ M * w - w ∧
      c₁ * d₀ * ((M * w - w) * (max (2 * h + 5) (4 * h + 1) + 1)) ≤ s ∧
      h * (M * w - w + 1) + 1 ≤ n ∧ M * w ≤ n ∧
      a * ((M * w : ℕ) / (n : ℝ)) ≤ 1 / 4 ∧
      64 * m * (a * ((M * w : ℕ) / (n : ℝ))) ^ 2 ≤ w + 1 ∧
      (n : ℝ) / (128 * Δ * a ^ 2 * M ^ 2) + w * (1 + Real.log ((M * w : ℕ) / (w : ℝ))) ≤
        ((h - 1 : ℕ) : ℝ) * (M * w - w : ℕ) ^ 2 / n := by
  set D : ℝ := 64 * Δ * a ^ 2 * M ^ 2 with hDdef
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have ha2 : 1 ≤ a ^ 2 := one_le_pow₀ ha
  have hD1 : (M : ℝ) ≤ D := by
    have hΔa : (1 : ℝ) ≤ Δ * a ^ 2 := one_le_mul_of_one_le_of_one_le hΔ ha2
    have : (1 : ℝ) ≤ 64 * Δ * a ^ 2 * M := by nlinarith
    calc (M : ℝ) = 1 * M := by ring
      _ ≤ 64 * Δ * a ^ 2 * M * M := by gcongr
      _ = D := by ring
  have hDpos : 0 < D := by linarith
  have hn1 : (1 : ℝ) ≤ n / D := by rw [le_div_iff₀ hDpos]; linarith
  have hnpos : (0 : ℝ) < n := by linarith
  set w := ⌊(n : ℝ) / D⌋₊ with hw
  have hw1 : 1 ≤ w := Nat.le_floor (by simpa using hn1)
  have hwx : (w : ℝ) ≤ n / D := Nat.floor_le (by positivity)
  have hxw : (n : ℝ) / D < w + 1 := Nat.lt_floor_add_one _
  have hw1' : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  clear_value w D
  have W1 : D * w ≤ n := by rw [le_div_iff₀ hDpos] at hwx; linarith
  have W2 : (n : ℝ) ≤ 2 * D * w := by
    rw [div_lt_iff₀ hDpos] at hxw; nlinarith
  have hkw : M * w - w = (M - 1) * w := by rw [Nat.sub_mul, one_mul]
  have hkw' : ((M * w - w : ℕ) : ℝ) = ((M : ℝ) - 1) * w := by
    rw [hkw]; push_cast [show 1 ≤ M by omega]; ring
  have hk'1 : 1 ≤ M * w - w := by rw [hkw]; exact Nat.mul_le_mul (by omega : 1 ≤ M - 1) hw1
  have hmax : max (2 * h + 5) (4 * h + 1) + 1 = 4 * h + 2 := by omega
  -- `c₁ d₀ (k − w)(4h+2) ≤ s`
  have hBs : c₁ * d₀ * ((M * w - w) * (max (2 * h + 5) (4 * h + 1) + 1)) ≤ s := by
    rw [hmax]
    have hle : (((c₁ * d₀ * (4 * h + 2) : ℕ) : ℝ)) * (M * w) ≤ s := by
      have hpos : (0 : ℝ) < 64 * Δ * a ^ 2 * M := by positivity
      have : ((c₁ * d₀ * (4 * h + 2) : ℕ) : ℝ) * (M * w) * (64 * Δ * a ^ 2 * M) ≤
          s * (64 * Δ * a ^ 2 * M) := by
        have hc0 : (0 : ℝ) ≤ ((c₁ * d₀ * (4 * h + 2) : ℕ) : ℝ) := by positivity
        calc ((c₁ * d₀ * (4 * h + 2) : ℕ) : ℝ) * (M * w) * (64 * Δ * a ^ 2 * M)
            = ((c₁ * d₀ * (4 * h + 2) : ℕ) : ℝ) * (D * w) := by rw [hDdef]; ring
          _ ≤ ((c₁ * d₀ * (4 * h + 2) : ℕ) : ℝ) * n := by gcongr
          _ ≤ 64 * Δ * a ^ 2 * M * s := hBM
          _ = s * (64 * Δ * a ^ 2 * M) := by ring
      exact le_of_mul_le_mul_right this hpos
    have hnat : c₁ * d₀ * (4 * h + 2) * (M * w) ≤ s := by exact_mod_cast hle
    calc c₁ * d₀ * ((M * w - w) * (4 * h + 2)) = c₁ * d₀ * (4 * h + 2) * (M * w - w) := by ring
      _ ≤ c₁ * d₀ * (4 * h + 2) * (M * w) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ s := hnat
  have hsn' : (s : ℝ) ≤ n := by exact_mod_cast hsn
  refine ⟨w, hw1, Nat.le_mul_of_pos_left _ (by omega), hk'1, hBs, ?_, ?_, ?_, ?_, ?_⟩
  · -- `h(k'+1)+1 ≤ (4h+2)k' ≤ s ≤ n`
    rw [hmax] at hBs
    have h1 : 1 ≤ c₁ * d₀ := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h2 : (M * w - w) * (4 * h + 2) ≤ c₁ * d₀ * ((M * w - w) * (4 * h + 2)) :=
      Nat.le_mul_of_pos_left _ h1
    nlinarith
  · have : ((M * w : ℕ) : ℝ) ≤ n := by push_cast; nlinarith
    exact_mod_cast this
  · have hk : ((M * w : ℕ) : ℝ) = M * w := by push_cast; ring
    rw [hk, show a * ((M : ℝ) * w / n) = (a * M * w) / n by ring, div_le_iff₀ hnpos]
    have hΔa : a ≤ Δ * a ^ 2 := by nlinarith
    have h4 : 4 * a * M ≤ D := by
      rw [hDdef]
      have hMM : (M : ℝ) ≤ M ^ 2 := by nlinarith
      calc 4 * a * M ≤ 4 * (Δ * a ^ 2) * M := by gcongr
        _ ≤ 4 * (Δ * a ^ 2) * M ^ 2 := by gcongr
        _ ≤ 64 * Δ * a ^ 2 * M ^ 2 := by nlinarith
    have h5 : 4 * a * M * w ≤ D * w := mul_le_mul_of_nonneg_right h4 (by positivity)
    linarith
  · have hk : ((M * w : ℕ) : ℝ) = M * w := by push_cast; ring
    rw [hk]
    have e : 64 * (m : ℝ) * (a * (M * w / n)) ^ 2 = 64 * (m * (a ^ 2 * M ^ 2 * w ^ 2)) / n ^ 2 := by
      ring
    rw [e, div_le_iff₀ (by positivity)]
    have hX : (0 : ℝ) ≤ a ^ 2 * M ^ 2 * w ^ 2 := by positivity
    have h1 : (m : ℝ) * (a ^ 2 * M ^ 2 * w ^ 2) ≤ Δ * n * (a ^ 2 * M ^ 2 * w ^ 2) :=
      mul_le_mul_of_nonneg_right hm hX
    have h2 : 64 * (Δ * n * (a ^ 2 * M ^ 2 * w ^ 2)) = (D * w) * (w * n) := by rw [hDdef]; ring
    have h3 : (D * w) * (w * n) ≤ n * (w * n) := mul_le_mul_of_nonneg_right W1 (by positivity)
    have h4 : (n : ℝ) * (w * n) ≤ (w + 1) * n ^ 2 := by
      calc (n : ℝ) * (w * n) = w * n ^ 2 := by ring
        _ ≤ (w + 1) * n ^ 2 := by gcongr; linarith
    linarith
  · have hratio : ((M * w : ℕ) : ℝ) / w = M := by
      push_cast; field_simp
    rw [hratio, hkw']
    have hlog : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
    have hh1 : (0 : ℝ) ≤ ((h - 1 : ℕ) : ℝ) := by positivity
    have hM2 : (M : ℝ) ^ 2 / 4 ≤ ((M : ℝ) - 1) ^ 2 := by
      have e : ((M : ℝ) - 1) ^ 2 - M ^ 2 / 4 = (3 * M - 2) * (M - 2) / 4 := by ring
      have : 0 ≤ (3 * (M : ℝ) - 2) * (M - 2) / 4 :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
      linarith
    have hA : 0 < 128 * Δ * a ^ 2 * M ^ 2 := by positivity
    have hW2 : (n : ℝ) ≤ 128 * Δ * a ^ 2 * M ^ 2 * w :=
      calc (n : ℝ) ≤ 2 * D * w := W2
        _ = 128 * Δ * a ^ 2 * M ^ 2 * w := by rw [hDdef]; ring
    have hw0 : (0 : ℝ) ≤ w := by positivity
    have hB0 : (0 : ℝ) < 512 * Δ * a ^ 2 := by positivity
    have step1 : ((h - 1 : ℕ) : ℝ) * w / (512 * Δ * a ^ 2) ≤
        ((h - 1 : ℕ) : ℝ) * (((M : ℝ) - 1) * w) ^ 2 / n := by
      rw [div_le_div_iff₀ hB0 hnpos]
      have hc : (w : ℝ) * n ≤ (((M : ℝ) - 1) * w) ^ 2 * (512 * Δ * a ^ 2) := by
        calc (w : ℝ) * n ≤ w * (128 * Δ * a ^ 2 * M ^ 2 * w) :=
              mul_le_mul_of_nonneg_left hW2 hw0
          _ = (512 * Δ * a ^ 2) * ((M : ℝ) ^ 2 / 4 * w ^ 2) := by ring
          _ ≤ (512 * Δ * a ^ 2) * (((M : ℝ) - 1) ^ 2 * w ^ 2) := by gcongr
          _ = (((M : ℝ) - 1) * w) ^ 2 * (512 * Δ * a ^ 2) := by ring
      calc ((h - 1 : ℕ) : ℝ) * w * n = ((h - 1 : ℕ) : ℝ) * (w * n) := by ring
        _ ≤ ((h - 1 : ℕ) : ℝ) * ((((M : ℝ) - 1) * w) ^ 2 * (512 * Δ * a ^ 2)) :=
          mul_le_mul_of_nonneg_left hc hh1
        _ = _ := by ring
    have step2 : 2 * w * (1 + Real.log M) ≤ ((h - 1 : ℕ) : ℝ) * w / (512 * Δ * a ^ 2) := by
      rw [le_div_iff₀ hB0]
      calc 2 * w * (1 + Real.log M) * (512 * Δ * a ^ 2)
          = w * (1024 * Δ * a ^ 2 * (1 + Real.log M)) := by ring
        _ ≤ w * ((h - 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hhM hw0
        _ = _ := by ring
    have step3 : (n : ℝ) / (128 * Δ * a ^ 2 * M ^ 2) ≤ w * (1 + Real.log M) := by
      rw [div_le_iff₀ hA]
      have : (w : ℝ) ≤ w * (1 + Real.log M) := le_mul_of_one_le_right hw0 (by linarith)
      calc (n : ℝ) ≤ 128 * Δ * a ^ 2 * M ^ 2 * w := hW2
        _ = w * (128 * Δ * a ^ 2 * M ^ 2) := by ring
        _ ≤ w * (1 + Real.log M) * (128 * Δ * a ^ 2 * M ^ 2) :=
          mul_le_mul_of_nonneg_right this hA.le
    linarith

/-- Paying for the alteration: `exp(Y) ≤ 2 C(k,w) L` and `X + w(1 + ln(k/w)) ≤ Y` give
`exp(X) ≤ 2 L`. -/
theorem exp_pay {X Y L : ℝ} {k w : ℕ} (hw : 1 ≤ w) (hY : Real.exp Y ≤ 2 * k.choose w * L)
    (hXY : X + w * (1 + Real.log (k / w)) ≤ Y) : Real.exp X ≤ 2 * L := by
  have hC := choose_le_exp (k := k) hw
  have hL : 0 ≤ L := by
    by_contra hneg
    push Not at hneg
    have : 2 * (k.choose w : ℝ) * L ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg.le
    linarith [Real.exp_pos Y]
  have h1 : Real.exp X * Real.exp (w * (1 + Real.log (k / w))) ≤ Real.exp Y := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 hXY
  have hZ := Real.exp_pos (w * (1 + Real.log (k / w)))
  have : Real.exp X * Real.exp (w * (1 + Real.log (k / w))) ≤
      2 * L * Real.exp (w * (1 + Real.log (k / w))) := by
    calc _ ≤ Real.exp Y := h1
      _ ≤ 2 * k.choose w * L := hY
      _ = 2 * L * k.choose w := by ring
      _ ≤ 2 * L * Real.exp (w * (1 + Real.log (k / w))) := by gcongr
  exact le_of_mul_le_mul_right this hZ

/-- **exp(Ω(n)) on bounded-degree expanders, unconditionally.** Let `S` be a 5-wiring with
`Expands S s`, variable degree `≤ d₀`, `1 ≤ m ≤ Δ n`, and let `a = (1024 (5 d₀)²)²`. If naturals
`M, h ≥ 2` satisfy `h − 1 ≥ 1024 Δ a² (1 + ln M)` and `72 d₀ (4h+2) n ≤ 64 Δ a² M s`, and
`360 d₀ ≤ s ≤ n`, `n ≥ 64 Δ a² M²`, then every Res(⊕) refutation of the canonical CNF (every
3-forcing `P`, every `y`) has `exp(n / (128 Δ a² M²)) ≤ 2 (3·size + 32 m)`.
With `s ≥ n/σ`, the conditions on `M, h` do not depend on `n` (take `M ≈ C d₀ σ log(d₀ σ)`,
`h ≈ 1024 Δ a² (1 + ln M)`), so the size is `exp(Ω(n))`. -/
theorem resLin_braun_expanding_lin {P : (Fin 5 → Bool) → Bool} (hP : Forcing3 P)
    (S : Wiring n m) (hm : 0 < m) {s d₀ : ℕ} (hexp : Expands S s) (hd₀ : 1 ≤ d₀)
    (hdeg : ∀ v, (univ.filter fun q : Fin m × Fin 5 => S q.1 q.2 = v).card ≤ d₀)
    {Δ : ℝ} (hΔ : 1 ≤ Δ) (hmΔ : (m : ℝ) ≤ Δ * n) (M h : ℕ) (hM : 2 ≤ M) (hh : 2 ≤ h)
    (hhM : 1024 * Δ * (((1024 * (5 * d₀) ^ 2 : ℕ) : ℝ) ^ 2) ^ 2 * (1 + Real.log M) ≤
      ((h - 1 : ℕ) : ℝ))
    (hBM : ((72 * d₀ * (4 * h + 2) : ℕ) : ℝ) * n ≤
      64 * Δ * (((1024 * (5 * d₀) ^ 2 : ℕ) : ℝ) ^ 2) ^ 2 * M * s)
    (hnM : 64 * Δ * (((1024 * (5 * d₀) ^ 2 : ℕ) : ℝ) ^ 2) ^ 2 * M ^ 2 ≤ n)
    (hs : 360 * d₀ ≤ s) (hsn : s ≤ n)
    (y : Fin m → Bool) {l : List (LinClause n)}
    (hl : ResLin (canonCNF (fun _ => P) (fun j k => S j k) y) l)
    (hbot : (∅ : LinClause n) ∈ l) :
    Real.exp (n / (128 * Δ * (((1024 * (5 * d₀) ^ 2 : ℕ) : ℝ) ^ 2) ^ 2 * M ^ 2)) ≤
      2 * (3 * l.length + 32 * m) := by
  have ha : (1 : ℝ) ≤ ((1024 * (5 * d₀) ^ 2 : ℕ) : ℝ) ^ 2 := by
    have : 1 ≤ 1024 * (5 * d₀) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
    exact one_le_pow₀ (by exact_mod_cast this)
  obtain ⟨w, hw1, hwk, hk', hB, hhk, hkn, hz, hE, hX⟩ :=
    lin_params ha hΔ hM hh (by norm_num : 1 ≤ 72) hd₀ hmΔ hhM hBM hnM hsn
  have hmain := resLin_braun_linear hP S hm hexp hd₀ hdeg h (M * w) w (by omega) hk' hwk
    hB hs hhk hkn hz hE y hl hbot
  exact exp_pay hw1 hmain hX

end PCLower
