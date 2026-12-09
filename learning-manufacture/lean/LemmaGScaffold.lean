import LemmaGRandom

/-! # Scaffold: from PC degree to DAG-like Res(⊕) size (Pang's degree–size relation)

* `ResLin Ax l`: DAG-like Res(⊕) = Res(PC₁/𝔽₂) derivations (Pang's syntactic rules: axioms,
  the Boolean axioms `(xᵢ = 0) ∨ (xᵢ = 1)` and `(0 = 0)`, linear combination, weakening,
  deletion of `0 = 1`), as the list of lines; its size is the length. `resLin_sound`.
* **`PangDegreeSize`** (a `Prop`, proved in `PangBridge.lean` as `pangDegreeSize_holds` from Attia
  Ahmed's Lean formalisation of Pang's theorem): Pang, arXiv 2610.00837, Thm 1.1 with
  `p = 2`, `r = 1` (Thm 1.1): if the PC encoding of a width-`w` CNF on `n` variables has no
  degree-`D` refutation over `𝔽₂` and `D ≥ max(32, 8w)`, every Res(⊕) refutation has size
  `≥ exp(D²/(2048n))`.
* **`resLin_hardness_random`** (proved *from* `PangDegreeSize`): all but a
  `(128K⁴ + 144MΛ)/n` fraction of wirings have, for every 3-forcing `P` (e.g. `maj5`) and every
  `y`, every Res(⊕) refutation of the canonical CNF of size `≥ exp(⌊n/(72MΛ)⌋²/(2048n))`.
* `resLin_certifies_no_key`: such a refutation certifies that `post y` has no lived key
  (`key_iff_sat`), so these are lower bounds on non-forgeability certificates for the learner.
-/

set_option linter.unusedSectionVars false

namespace PCLower

open Finset HardHalf OrderNecessity OrderNecessity.GoldLocal

variable {n m : ℕ}

/-- DAG-like Res(⊕) derivations from the clause set `Ax`, newest line first. -/
inductive ResLin (Ax : Set (Clause (Fin n))) : List (LinClause n) → Prop
  | nil : ResLin Ax []
  | ax {l C} : ResLin Ax l → C ∈ Ax → ResLin Ax (toLin C :: l)
  | bool {l} (i : Fin n) : ResLin Ax l → ResLin Ax ({(Pi.single i 1, 0), (Pi.single i 1, 1)} :: l)
  | zero {l} : ResLin Ax l → ResLin Ax ({(0, 0)} :: l)
  | lin {l A B} {f g : Fin n → ZMod 2} {a b : ZMod 2} : ResLin Ax l → insert (f, a) A ∈ l →
      insert (g, b) B ∈ l → ResLin Ax (insert (f + g, a + b) (A ∪ B) :: l)
  | weak {l A B} : ResLin Ax l → A ∈ l → A ⊆ B → ResLin Ax (B :: l)
  | del {l A} : ResLin Ax l → insert (0, 1) A ∈ l → ResLin Ax (A :: l)

/-- Soundness: every line is satisfied by every assignment satisfying the axioms. -/
theorem resLin_sound {Ax : Set (Clause (Fin n))} {x : Fin n → Bool} (hx : ∀ C ∈ Ax, C.Sat x) :
    ∀ {l}, ResLin Ax l → ∀ D ∈ l, D.Sat x := by
  intro l h
  induction h with
  | nil => intro D hD; simp at hD
  | ax _ hC ih =>
    intro D hD
    rcases List.mem_cons.1 hD with rfl | hD
    · exact (toLin_sat _ x).2 (hx _ hC)
    · exact ih D hD
  | bool i _ ih =>
    intro D hD
    rcases List.mem_cons.1 hD with rfl | hD
    · cases hxi : x i
      · exact ⟨_, mem_insert_self _ _, by simp [lin_single, hxi]⟩
      · exact ⟨_, mem_insert_of_mem (mem_singleton_self _), by simp [lin_single, hxi]⟩
    · exact ih D hD
  | zero _ ih =>
    intro D hD
    rcases List.mem_cons.1 hD with rfl | hD
    · exact ⟨_, mem_singleton_self _, lin_zero x⟩
    · exact ih D hD
  | @lin l A B f g a b _ h1 h2 ih =>
    intro D hD
    rcases List.mem_cons.1 hD with rfl | hD
    · obtain ⟨p, hp, hpx⟩ := ih _ h1
      obtain ⟨q, hq, hqx⟩ := ih _ h2
      rcases mem_insert.1 hp with rfl | hp
      · rcases mem_insert.1 hq with rfl | hq
        · exact ⟨_, mem_insert_self _ _, by rw [lin_add, hpx, hqx]⟩
        · exact ⟨q, mem_insert_of_mem (mem_union_right _ hq), hqx⟩
      · exact ⟨p, mem_insert_of_mem (mem_union_left _ hp), hpx⟩
    · exact ih D hD
  | weak _ hA hAB ih =>
    intro D hD
    rcases List.mem_cons.1 hD with rfl | hD
    · obtain ⟨p, hp, hpx⟩ := ih _ hA
      exact ⟨p, hAB hp, hpx⟩
    · exact ih D hD
  | del _ hA ih =>
    intro D hD
    rcases List.mem_cons.1 hD with rfl | hD
    · obtain ⟨p, hp, hpx⟩ := ih _ hA
      rcases mem_insert.1 hp with rfl | hp
      · simp [lin_zero] at hpx
      · exact ⟨p, hp, hpx⟩
    · exact ih D hD

/-- **Pang's degree–size relation for Res(⊕)** (arXiv 2610.00837, Thm 1.1 with `p = 2`,
`r = 1`; proved in `PangBridge.lean` as `pangDegreeSize_holds`, from Ahmed's formalisation). -/
def PangDegreeSize : Prop :=
  ∀ (n : ℕ) (Ax : Set (Clause (Fin n))) (w D : ℕ), (∀ C ∈ Ax, C.card ≤ w) → max 32 (8 * w) ≤ D →
    ¬ PCRefutes (clausePoly (ZMod 2) '' Ax) D →
    ∀ l, ResLin Ax l → (∅ : LinClause n) ∈ l → Real.exp ((D : ℝ) ^ 2 / (2048 * n)) ≤ l.length

/-- Every Res(⊕) refutation (for every `y`) of the canonical CNF of `goldCSP P S y` has at least
`exp c` lines. -/
def HardCertResLin (P : (Fin 5 → Bool) → Bool) (S : Wiring n m) (c : ℝ) : Prop :=
  ∀ (y : Fin m → Bool) (l : List (LinClause n)),
    ResLin (canonCNF (fun _ => P) (fun j k => S j k) y) l → (∅ : LinClause n) ∈ l →
      Real.exp c ≤ l.length

open Classical in
/-- **Composed corollary (conditional on `PangDegreeSize`).** With `m ≤ Δn`, `Δ ≥ 1`,
`n ≥ 2880MΛ`: all but a `(128K⁴ + 144MΛ)/n` fraction of the wirings have, for every 3-forcing `P`
(e.g. `maj5`) and every `y`, every Res(⊕) refutation of the canonical CNF of size
`≥ exp(⌊n/(72MΛ)⌋² / (2048n))`, i.e. `exp(Ω(n))`. -/
theorem resLin_hardness_random (hPang : PangDegreeSize) {Δ : ℝ} (hΔ : 1 ≤ Δ)
    (hm : (m : ℝ) ≤ Δ * n) (hn : 2880 * Mc Δ * Lc Δ ≤ n) :
    ((univ.filter fun S : Wiring n m => ¬ ∀ P, Forcing3 P →
        HardCertResLin P S (((n / (72 * Mc Δ * Lc Δ) : ℕ) : ℝ) ^ 2 / (2048 * n))).card : ℝ) ≤
      (128 * Kc Δ ^ 4 + 144 * Mc Δ * Lc Δ) / n * Fintype.card (Wiring n m) := by
  refine le_trans (Nat.cast_le.2 (card_le_card ?_)) (pc_hardness_random hΔ hm (by
    have : 360 * Mc Δ * Lc Δ ≤ 2880 * Mc Δ * Lc Δ := by
      gcongr; norm_num
    omega))
  intro S hS
  simp only [mem_filter, mem_univ, true_and] at hS ⊢
  intro h
  apply hS
  intro P hP y l hl hbot
  set a := n / (72 * Mc Δ * Lc Δ)
  -- `a ≥ 40`
  have hK1 := one_le_Kc hΔ
  have hMpos : 1 ≤ Mc Δ := by
    have : (1 : ℝ) ≤ Mc Δ := by
      have : 64 * Kc Δ ^ 4 ≤ (Mc Δ : ℝ) := Nat.le_ceil _
      nlinarith [one_le_pow₀ (n := 4) hK1]
    exact_mod_cast this
  have hΛ : 4 ≤ Lc Δ := by simp [Lc]
  have ha : 40 ≤ a := by
    have hN : 0 < 72 * Mc Δ * Lc Δ := by positivity
    rw [Nat.le_div_iff_mul_le hN]
    nlinarith
  refine hPang n _ 5 a (canonCNF_width _ _ y) (by omega) (fun hr => ?_) l hl hbot
  have := h P hP (ZMod 2) y a hr
  omega

/-- A Res(⊕) refutation of the canonical CNF certifies that `post y` has no lived key. -/
theorem resLin_certifies_no_key {P : (Fin 5 → Bool) → Bool} {S : Wiring n m} {y : Fin m → Bool}
    {l : List (LinClause n)} (hl : ResLin (canonCNF (fun _ => P) (fun j k => S j k) y) l)
    (hbot : (∅ : LinClause n) ∈ l) : ¬ ∃ h, IsKey (fun _ => P) (fun j k => S j k) y h := by
  intro hk
  have hS : ∀ j, ∃ k k', (fun j k => S j k) j k ≠ (fun j k => S j k) j k' :=
    fun j => ⟨0, 1, fun h => absurd ((S j).injective h) (by decide)⟩
  obtain ⟨x, hx⟩ := (key_iff_sat hS y).1 hk
  have hAx : ∀ C ∈ canonCNF (fun _ => P) (fun j k => S j k) y, C.Sat x := by
    intro C hC
    obtain ⟨T, -, hT⟩ := canonCNF_imp _ _ y C hC
    exact hT x fun i _ => hx i
  obtain ⟨p, hp, -⟩ := resLin_sound hAx hl ∅ hbot
  simp at hp

end PCLower
