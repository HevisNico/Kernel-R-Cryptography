import MajXorRandom
import LemmaGScaffold

/-! # Res(⊕) lower bounds for the MAJ5∘XOR_3 learner, conditional on `PangDegreeSize`

* `extCNF_width`: the extended CNF has width `≤ 5`; `extCNF_sat`: `extend x` satisfies it when
  `mxF r S x = y`.
* `resLin_certifies_no_mxkey`: a Res(⊕) refutation of `extCNF r S y` certifies that the
  learner's public state `post (extY y)` has no lived key (`mx_key_iff_sat`).
* **`resLin_ext_expanding`** (from `PangDegreeSize`): on a fixed 15-wiring with
  `|N(T)| ≥ 55|T|/4` (`|T| ≤ s`) and variable degree `≤ d₀`, if `40 ≤ D₀ ≤ s/(1092 d₀)` then every
  Res(⊕) refutation of the extended CNF has size `≥ exp(D₀²/(2048(n+5m)))`.
* **`resLin_ext_random`** (from `PangDegreeSize`): with `m ≤ Δn`, `n ≥ 43680MΛ`, all but a
  `(448K⁴ + 2184MΛ)/n` fraction of the 15-wirings have, for every `y`, every Res(⊕) refutation of
  the extended CNF of size `≥ exp(⌊n/(1092MΛ)⌋²/(2048(n+5m)))`, i.e. `exp(Ω(n))` for `m = O(n)`.

The hypothesis `PCLower.PangDegreeSize` (Pang, arXiv 2610.00837, Thm 1.1 with `p = 2`, `r = 1`)
is proved in `PangBridge.lean`, which also states the unconditional versions.
-/

set_option linter.unusedSectionVars false

namespace MajXor

open Finset HardHalf PCLower OrderNecessity OrderNecessity.NativeGold

variable {n m : ℕ}

theorem extCNF_width (r : ℕ) (S : WiringK (5 * r) n m) (y : Fin m → Bool) :
    ∀ C ∈ extCNF r S y, C.card ≤ 5 := by
  rintro _ ⟨c, z, -, rfl⟩
  exact card_image_le.trans (by simp)

theorem extCNF_sat (r : ℕ) (hr : r ≤ 4) (S : WiringK (5 * r) n m) (x : Fin n → Bool) :
    ∀ C ∈ extCNF r S (mxF r (fun j p => S j p) x), C.Sat (extend r (fun j p => S j p) x) := by
  rintro _ ⟨c, z, hz, rfl⟩
  have hc := extend_sat r hr (fun j p => S j p) x c
  have hne : (fun q => extend r (fun j p => S j p) x (extS r (fun j p => S j p) c q)) ≠ z :=
    fun e => hz (e ▸ hc)
  obtain ⟨q, hq⟩ := Function.ne_iff.1 hne
  refine ⟨(extS r (fun j p => S j p) c q, !z q), mem_image.2 ⟨q, mem_univ _, rfl⟩, ?_⟩
  simp only at hq ⊢
  cases h1 : extend r (fun j p => S j p) x (extS r (fun j p => S j p) c q) <;>
    cases h2 : z q <;> simp_all

/-- A Res(⊕) refutation of the extended CNF certifies that the MAJ5∘XOR_r learner's public state
of `y` has no lived key. -/
theorem resLin_certifies_no_mxkey (r : ℕ) (hr : r ≤ 4) {S : WiringK (5 * r) n m}
    {y : Fin m → Bool} {l : List (LinClause (n + m * 5))} (hl : ResLin (extCNF r S y) l)
    (hbot : (∅ : LinClause (n + m * 5)) ∈ l) : ¬ ∃ h, MxKey r (fun j p => S j p) y h := by
  intro hk
  obtain ⟨x, rfl⟩ := (mx_key_iff_sat r hr _ y).1 hk
  obtain ⟨p, hp, -⟩ := resLin_sound (extCNF_sat r hr S x) hl ∅ hbot
  simp at hp

/-- **Res(⊕) on a fixed expanding 15-wiring** (conditional on `PangDegreeSize`). -/
theorem resLin_ext_expanding (hPang : PangDegreeSize) (S : W15 n m) (y : Fin m → Bool)
    {s d₀ D₀ : ℕ} (hd₀ : 1 ≤ d₀) (hs : 16380 * d₀ ≤ s)
    (hexp : ∀ T : Finset (Fin m), T.card ≤ s → (55 / 4 : ℝ) * T.card ≤ (nbhdK S T).card)
    (hdeg : ∀ v, (univ.filter fun q : Fin m × Fin 15 => S q.1 q.2 = v).card ≤ d₀)
    (hD₀ : 40 ≤ D₀) (hD₀s : (D₀ : ℝ) ≤ s / (1092 * d₀))
    {l : List (LinClause (n + m * 5))} (hl : ResLin (extCNF 3 S y) l)
    (hbot : (∅ : LinClause (n + m * 5)) ∈ l) :
    Real.exp ((D₀ : ℝ) ^ 2 / (2048 * (n + m * 5 : ℕ))) ≤ l.length := by
  refine hPang (n + m * 5) _ 5 D₀ (extCNF_width 3 S y) (by omega) (fun hr => ?_) l hl hbot
  have := (majXor3_pc_degree (ZMod 2) S y hd₀ hs hexp hdeg).2 (by decide) D₀ hr
  linarith

open Classical in
/-- **Res(⊕) for the MAJ5∘XOR_3 learner on random wirings** (conditional on `PangDegreeSize`).
With `m ≤ Δn`, `Δ ≥ 1`, `n ≥ 43680MΛ`: all but a `(448K⁴ + 2184MΛ)/n` fraction of the
15-wirings have, for every `y`, every Res(⊕) refutation of the learner's extended CNF of size
`≥ exp(⌊n/(1092MΛ)⌋² / (2048(n+5m)))`. -/
theorem resLin_ext_random (hPang : PangDegreeSize) {Δ : ℝ} (hΔ : 1 ≤ Δ) (hm : (m : ℝ) ≤ Δ * n)
    (hn : 43680 * M15 Δ * L15 Δ ≤ n) :
    ((univ.filter fun S : W15 n m => ¬ ∀ (y : Fin m → Bool) (l : List (LinClause (n + m * 5))),
        ResLin (extCNF 3 S y) l → (∅ : LinClause (n + m * 5)) ∈ l →
          Real.exp (((n / (1092 * M15 Δ * L15 Δ) : ℕ) : ℝ) ^ 2 / (2048 * (n + m * 5 : ℕ))) ≤
            l.length).card : ℝ) ≤
      (448 * K15 Δ ^ 4 + 2184 * M15 Δ * L15 Δ) / n * Fintype.card (W15 n m) := by
  refine le_trans (Nat.cast_le.2 (card_le_card ?_)) (ext_pc_hardness_random hΔ hm (by
    have : 16380 * M15 Δ * L15 Δ ≤ 43680 * M15 Δ * L15 Δ := by gcongr; norm_num
    omega))
  intro S hS
  simp only [mem_filter, mem_univ, true_and] at hS ⊢
  intro h
  apply hS
  intro y l hl hbot
  set a := n / (1092 * M15 Δ * L15 Δ)
  have hK1 := one_le_K15 hΔ
  have hMpos : 1 ≤ M15 Δ := by
    have : (1 : ℝ) ≤ M15 Δ := by
      have : 224 * K15 Δ ^ 4 ≤ (M15 Δ : ℝ) := Nat.le_ceil _
      nlinarith [one_le_pow₀ (n := 4) hK1]
    exact_mod_cast this
  have hΛ : 4 ≤ L15 Δ := by simp [L15]
  have ha : 40 ≤ a := by
    have hN : 0 < 1092 * M15 Δ * L15 Δ := by positivity
    rw [Nat.le_div_iff_mul_le hN]
    nlinarith
  refine hPang (n + m * 5) _ 5 a (extCNF_width 3 S y) (by omega) (fun hr => ?_) l hl hbot
  have := h.2 (ZMod 2) (by decide) y a hr
  omega

end MajXor
