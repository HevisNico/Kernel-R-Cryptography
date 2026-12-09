import BraunLinearRandom

/-! # Proofs behind `Statement.lean`

`Statement.lean` restates the final DAG-like Res(⊕) / AffineDAG lower bound with textbook
definitions. This file proves it from the existing chain (`BraunLinearMain`, `BraunLinearRandom`),
phrased on the repository's definitions; the textbook definitions of `Statement.lean` unfold to
exactly these forms, so each theorem there is `by exact` a theorem here.

* `AffRef F L`: the semantic AffineDAG refutation (the body of `Statement.IsAffineRefutation`).
* `affRef_dag`: an `AffRef` of the canonical CNF is one of Braun's `AffineDAG`s whose initial
  clauses are entailed by canonical clauses; `dag_affRef`: conversely, every `AffineDAG` is an
  `AffRef` of the same size.
* `dag_braun_linear`, `dag_braun_expanding_lin`: `resLin_braun_linear` and
  `resLin_braun_expanding_lin` for arbitrary `AffineDAG`s.
* `affine_expander` (explicit constants), `affine_random`, and the asymptotic forms.
-/

set_option linter.unusedSectionVars false

namespace StatementProof

open Finset HardHalf PCLower MathResearch.PolynomialCalculus

variable {n m : ℕ}

/-! ## The semantic refutation system -/

/-- Semantic AffineDAG refutation of a CNF `F` with lines `L 0, …, L (N−1)`: each line is entailed
(on `𝔽₂ⁿ`) by one clause of `F`, or by two earlier lines; some line is empty. -/
def AffRef (F : Set (Clause (Fin n))) {N : ℕ} (L : Fin N → FiniteParityClause (Fin n)) : Prop :=
  (∀ i, (∃ C ∈ F, ∀ x : Fin n → ZMod 2, C.Sat (fun v => decide (x v = 1)) →
      MathResearch.clauseHolds (L i) x) ∨
    ∃ a b : Fin N, a < i ∧ b < i ∧ ∀ x, MathResearch.clauseHolds (L a) x →
      MathResearch.clauseHolds (L b) x → MathResearch.clauseHolds (L i) x) ∧
  ∃ i, L i = ∅

/-- The initial clauses of the `AffineDAG` of an `AffRef`. -/
def affInit (F : Set (Clause (Fin n))) : Set (FiniteParityClause (Fin n)) :=
  {D | ∃ C ∈ F, ∀ x : Fin n → ZMod 2, C.Sat (fun v => decide (x v = 1)) →
    MathResearch.clauseHolds D x}

theorem affRef_dag {F : Set (Clause (Fin n))} {N : ℕ} {L : Fin N → FiniteParityClause (Fin n)}
    (h : AffRef F L) : Nonempty (AffineDAG (affInit F) L) := by
  classical
  refine ⟨⟨fun i => ?_⟩⟩
  by_cases hI : L i ∈ affInit F
  · exact .initial hI
  · have hex := (h.1 i).resolve_left hI
    have ha := Classical.choose_spec hex
    have hb := Classical.choose_spec ha
    exact .binary (Classical.choose hex) (Classical.choose ha) hb.1 hb.2.1 hb.2.2

/-- The canonical clauses cover `affInit` of the canonical CNF. -/
theorem affInit_cover (P : (Fin 5 → Bool) → Bool) (S : WiringK 5 n m) (y : Fin m → Bool) :
    ∀ D ∈ affInit (canonCNF (fun _ => P) (fun j k => S j k) y), ∃ q : CanonIdx P y,
      MathResearch.clauseEntails (canonA P S y q) D := by
  rintro D ⟨C, ⟨j, z, hz, rfl⟩, hC⟩
  refine ⟨⟨(j, z), hz⟩, fun x hx => hC x ?_⟩
  rw [canonA, linCl_holds, toLin_sat] at hx
  exact hx

theorem mem_insert_inst {α : Type*} (inst : DecidableEq α) {g u : α} {A : Finset α}
    (h : g ∈ @insert _ _ (@Finset.instInsert _ inst) u A) : g = u ∨ g ∈ A :=
  (@Finset.mem_insert _ inst A g u).1 h

theorem mem_union_inst {α : Type*} (inst : DecidableEq α) {g : α} {A B : Finset α}
    (h : g ∈ A ∨ g ∈ B) : g ∈ @Union.union _ (@Finset.instUnion _ inst) A B :=
  (@Finset.mem_union _ inst A B g).2 h

/-- Every `AffineDAG` (all four of Braun's rules) whose initial clauses are entailed by clauses
of `F`, with an empty line, is an `AffRef` of `F` with the same lines. -/
theorem dag_affRef {F : Set (Clause (Fin n))} {I : Set (FiniteParityClause (Fin n))} {N : ℕ}
    {L : Fin N → FiniteParityClause (Fin n)} (dag : AffineDAG I L)
    (hI : ∀ D ∈ I, ∃ C ∈ F, ∀ x : Fin n → ZMod 2, C.Sat (fun v => decide (x v = 1)) →
      MathResearch.clauseHolds D x)
    (hbot : ∃ i, L i = ∅) : AffRef F L := by
  refine ⟨fun i => ?_, hbot⟩
  cases dag.step i with
  | initial h => exact Or.inl (hI _ h)
  | weaken a ha he => exact Or.inr ⟨a, a, ha, ha, fun x hx _ => he x hx⟩
  | resolve a b A B u ha hb hA hB hT =>
    refine Or.inr ⟨a, b, ha, hb, fun x hx hy => ?_⟩
    rw [hT]; rw [hA] at hx; rw [hB] at hy
    obtain ⟨g, hg, hgx⟩ := hx
    obtain ⟨g', hg', hg'x⟩ := hy
    rcases mem_insert_inst _ hg with rfl | hg
    · rcases mem_insert_inst _ hg' with rfl | hg'
      · simp only [MathResearch.oppositeParity_apply, hgx] at hg'x
        exact absurd hg'x (by decide)
      · exact ⟨g', mem_union_inst _ (Or.inr hg'), hg'x⟩
    · exact ⟨g, mem_union_inst _ (Or.inl hg), hgx⟩
  | binary a b ha hb hs => exact Or.inr ⟨a, b, ha, hb, hs⟩

/-- Res(⊕) (`PCLower.ResLin`) refutations are `AffRef`s with the same number of lines. -/
theorem resLin_affRef {F : Set (Clause (Fin n))} {l : List (LinClause n)} (h : ResLin F l)
    (hbot : (∅ : LinClause n) ∈ l) :
    ∃ L : Fin l.length → FiniteParityClause (Fin n), AffRef F L := by
  classical
  obtain ⟨C, ⟨dag⟩, finish, hfin⟩ := resLin_affineDAG h hbot
  have hF : F.Nonempty := by
    by_contra hF
    have hx : ∀ C ∈ F, C.Sat (fun _ : Fin n => false) := fun C hC => (hF ⟨C, hC⟩).elim
    obtain ⟨p, hp, -⟩ := resLin_sound hx h ∅ hbot
    simp at hp
  refine ⟨C, dag_affRef dag ?_ ⟨finish, hfin⟩⟩
  rintro D (⟨C', hC', rfl⟩ | htaut)
  · refine ⟨C', hC', fun x hx => ?_⟩
    rw [linCl_holds, toLin_sat]; exact hx
  · obtain ⟨C₀, hC₀⟩ := hF
    exact ⟨C₀, hC₀, fun x _ => htaut x⟩

/-- The CNF encodes the CSP. -/
theorem canonCNF_sat_iff (P : (Fin 5 → Bool) → Bool) (S : WiringK 5 n m) (y : Fin m → Bool)
    (x : Fin n → Bool) :
    (∀ C ∈ canonCNF (fun _ => P) (fun j k => S j k) y, C.Sat x) ↔
      ∀ j, P (fun i => x (S j i)) = y j := by
  constructor
  · intro h j
    by_contra hj
    obtain ⟨l, hl, hlx⟩ := h _ ⟨j, fun i => x (S j i), hj, rfl⟩
    obtain ⟨i, -, rfl⟩ := mem_image.1 hl
    simp only at hlx
    cases h : x (S j i) <;> rw [h] at hlx <;> simp at hlx
  · rintro h _ ⟨j, z, hz, rfl⟩
    have hne : (fun i => x (S j i)) ≠ z := fun e => hz (e ▸ h j)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    refine ⟨(S j i, !z i), mem_image.2 ⟨i, mem_univ _, rfl⟩, ?_⟩
    cases hc : x (S j i) <;> cases hz' : z i <;> simp_all

/-! ## Braun's bound for arbitrary AffineDAGs -/

/-- `resLin_good_bound` for an arbitrary `AffineDAG` with initial clauses covered by the
canonical clauses. -/
theorem dag_good_bound {P : (Fin 5 → Bool) → Bool} (hP : Stifled2 5 P) (S : WiringK 5 n m)
    (y : Fin m → Bool) [Nonempty (CanonIdx P y)] [Nonempty (Fin n)] {s : ℕ} (hs : 2 ≤ s)
    (hexp : ∀ T : Finset (Fin m), T.card ≤ s →
      ((5 : ℕ) - 1 - 1 / 4 : ℝ) * T.card ≤ (nbhdK S T).card)
    (h k : ℕ) (hh : 1 ≤ h) (hk : 1 ≤ k)
    (hD : ∀ X : Finset (Fin n), X.card ≤ k * (max (2 * h + 5) (4 * h + 1) + 1) →
      2 * (((gFrame P S y).nb X).card : ℝ) ≤ (1 - 2 * (1 / 4)) / 3 * s)
    (hvars : ∀ j, 2 * (((gFrame P S y).nb ((gFrame P S y).vars j)).card : ℝ) ≤
      (1 - 2 * (1 / 4)) / 3 * s)
    (Good : Finset (Finset (Fin n))) (hGk : ∀ t ∈ Good, t.card ≤ k)
    (hGs : ∀ t ∈ Good, (gFrame P S y).Sup s t = ∅)
    {I : Set (FiniteParityClause (Fin n))} {N : ℕ} (C : Fin N → FiniteParityClause (Fin n))
    (dag : AffineDAG I C) (finish : Fin N) (hfin : C finish = ∅)
    (cover : ∀ D ∈ I, ∃ q : CanonIdx P y, MathResearch.clauseEntails (canonA P S y q) D) :
    Good.card ≤ (3 * N + Fintype.card (CanonIdx P y)) *
      (n - (h * (k + 1) + 1) + k).choose k := by
  have key := braun_mn_bound (gFrame P S y) (δ := (1 - 2 * (1 / 4)) / 3) (by norm_num) hs
    (fun T hT => bd_card_ge P S y (by norm_num) hP T (hexp T hT)) h k 5 hh hk hD hvars
    _ (canon_hAx P S y) I C dag finish hfin (canonA P S y)
    (canonA_card P S y) cover (fun q => ⟨q, rfl⟩) Good hGk hGs
  simpa using key

/-- `resLin_braun_linear` for an arbitrary `AffineDAG` with `N` lines. -/
theorem dag_braun_linear {P : (Fin 5 → Bool) → Bool} (hP : Forcing3 P)
    (S : Wiring n m) (hm : 0 < m) {s d₀ : ℕ} (hexp : Expands S s) (hd₀ : 1 ≤ d₀)
    (hdeg : ∀ v, (univ.filter fun q : Fin m × Fin 5 => S q.1 q.2 = v).card ≤ d₀)
    (h k w : ℕ) (hh : 1 ≤ h) (hk : 1 ≤ k - w) (hwk : w ≤ k)
    (hB : 72 * d₀ * ((k - w) * (max (2 * h + 5) (4 * h + 1) + 1)) ≤ s) (hs : 360 * d₀ ≤ s)
    (hhk : h * (k - w + 1) + 1 ≤ n) (hkn : k ≤ n)
    (hz : ((1024 * (5 * d₀) ^ 2 : ℕ) : ℝ) ^ 2 * ((k : ℝ) / n) ≤ 1 / 4)
    (hE : 64 * m * ((((1024 * (5 * d₀) ^ 2 : ℕ) : ℝ) ^ 2 * ((k : ℝ) / n)) ^ 2) ≤ w + 1)
    (y : Fin m → Bool) {I : Set (FiniteParityClause (Fin n))} {N : ℕ}
    (C : Fin N → FiniteParityClause (Fin n)) (dag : AffineDAG I C) (finish : Fin N)
    (hfin : C finish = ∅)
    (cover : ∀ D ∈ I, ∃ q : CanonIdx P y, MathResearch.clauseEntails (canonA P S y q) D) :
    Real.exp (((h - 1 : ℕ) : ℝ) * (k - w : ℕ) ^ 2 / n) ≤
      2 * k.choose w * (3 * N + 32 * m) := by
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
  have hbraun := dag_good_bound hP2 S y (by omega) (expands_hexp hexp) h k' hh hk hD hvars
    Good hGk hGs C dag finish hfin cover
  have hgood := card_good_ge (ar := 5) P S y (by norm_num) hP2 (expands_hexp hexp)
    (card_nbrs_le S hdeg) (Dg := 5 * d₀) (by omega) hn k w hwk hkn
    (by norm_num; push_cast at hz; exact hz) (by norm_num; push_cast at hE; exact hE)
  have hfin := exp_bound_of_good' hh hk hhk (B := k.choose w) hgood hbraun
  have hJ := card_canonIdx_le P y
  have : ((3 * N + Fintype.card (CanonIdx P y) : ℕ) : ℝ) ≤ 3 * N + 32 * m := by
    have : 3 * N + Fintype.card (CanonIdx P y) ≤ 3 * N + 32 * m := by omega
    exact_mod_cast this
  have hB0 : (0 : ℝ) ≤ 2 * k.choose w := by positivity
  calc _ ≤ 2 * (k.choose w : ℝ) * ((3 * N + Fintype.card (CanonIdx P y) : ℕ) : ℝ) := by
        exact_mod_cast hfin
    _ ≤ _ := mul_le_mul_of_nonneg_left this hB0

/-- `resLin_braun_expanding_lin` for an arbitrary `AffineDAG` with `N` lines. -/
theorem dag_braun_expanding_lin {P : (Fin 5 → Bool) → Bool} (hP : Forcing3 P)
    (S : Wiring n m) (hm : 0 < m) {s d₀ : ℕ} (hexp : Expands S s) (hd₀ : 1 ≤ d₀)
    (hdeg : ∀ v, (univ.filter fun q : Fin m × Fin 5 => S q.1 q.2 = v).card ≤ d₀)
    {Δ : ℝ} (hΔ : 1 ≤ Δ) (hmΔ : (m : ℝ) ≤ Δ * n) (M h : ℕ) (hM : 2 ≤ M) (hh : 2 ≤ h)
    (hhM : 1024 * Δ * (((1024 * (5 * d₀) ^ 2 : ℕ) : ℝ) ^ 2) ^ 2 * (1 + Real.log M) ≤
      ((h - 1 : ℕ) : ℝ))
    (hBM : ((72 * d₀ * (4 * h + 2) : ℕ) : ℝ) * n ≤
      64 * Δ * (((1024 * (5 * d₀) ^ 2 : ℕ) : ℝ) ^ 2) ^ 2 * M * s)
    (hnM : 64 * Δ * (((1024 * (5 * d₀) ^ 2 : ℕ) : ℝ) ^ 2) ^ 2 * M ^ 2 ≤ n)
    (hs : 360 * d₀ ≤ s) (hsn : s ≤ n)
    (y : Fin m → Bool) {I : Set (FiniteParityClause (Fin n))} {N : ℕ}
    (C : Fin N → FiniteParityClause (Fin n)) (dag : AffineDAG I C) (finish : Fin N)
    (hfin : C finish = ∅)
    (cover : ∀ D ∈ I, ∃ q : CanonIdx P y, MathResearch.clauseEntails (canonA P S y q) D) :
    Real.exp (n / (128 * Δ * (((1024 * (5 * d₀) ^ 2 : ℕ) : ℝ) ^ 2) ^ 2 * M ^ 2)) ≤
      2 * (3 * N + 32 * m) := by
  have ha : (1 : ℝ) ≤ ((1024 * (5 * d₀) ^ 2 : ℕ) : ℝ) ^ 2 := by
    have : 1 ≤ 1024 * (5 * d₀) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
    exact one_le_pow₀ (by exact_mod_cast this)
  obtain ⟨w, hw1, hwk, hk', hB, hhk, hkn, hz, hE, hX⟩ :=
    lin_params ha hΔ hM hh (by norm_num : 1 ≤ 72) hd₀ hmΔ hhM hBM hnM hsn
  have hmain := dag_braun_linear hP S hm hexp hd₀ hdeg h (M * w) w (by omega) hk' hwk
    hB hs hhk hkn hz hE y C dag finish hfin cover
  exact exp_pay hw1 hmain hX

/-! ## Explicit constants -/

/-- `A = Δ a²`, `a = ρ²`, `ρ = 1024 (5d)²`. -/
noncomputable def cA (d : ℕ) (Δ : ℝ) : ℝ := Δ * (((1024 * (5 * d) ^ 2 : ℕ) : ℝ) ^ 2) ^ 2

/-- `B = 4620 d σ`. -/
noncomputable def cB (d : ℕ) (σ : ℝ) : ℝ := 4620 * d * σ

/-- `M = ⌈2B ln(2B)⌉ + 2`. -/
noncomputable def cM (d : ℕ) (σ : ℝ) : ℕ := ⌈2 * cB d σ * Real.log (2 * cB d σ)⌉₊ + 2

/-- The rate `1 / (128 A M²)`. -/
noncomputable def rate (d : ℕ) (Δ σ : ℝ) : ℝ := 1 / (128 * cA d Δ * (cM d σ : ℝ) ^ 2)

/-- The threshold `64 A M²`. -/
noncomputable def N0 (d : ℕ) (Δ σ : ℝ) : ℝ := 64 * cA d Δ * (cM d σ : ℝ) ^ 2

theorem one_le_a {d : ℕ} (hd : 1 ≤ d) : (1 : ℝ) ≤ ((1024 * (5 * d) ^ 2 : ℕ) : ℝ) ^ 2 := by
  have : 1 ≤ 1024 * (5 * d) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
  exact one_le_pow₀ (by exact_mod_cast this)

theorem one_le_cA {d : ℕ} {Δ : ℝ} (hd : 1 ≤ d) (hΔ : 1 ≤ Δ) : 1 ≤ cA d Δ := by
  have := one_le_pow₀ (n := 2) (one_le_a hd)
  unfold cA; nlinarith

theorem one_le_log_two_cB {d : ℕ} {σ : ℝ} (hd : 1 ≤ d) (hσ : 1 ≤ σ) :
    1 ≤ Real.log (2 * cB d σ) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (9240 : ℝ) ≤ 2 * cB d σ := by unfold cB; nlinarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

theorem cM_ge {d : ℕ} {σ : ℝ} (hd : 1 ≤ d) (hσ : 1 ≤ σ) :
    2 * cB d σ * Real.log (2 * cB d σ) ≤ cM d σ ∧ 9240 * d * σ ≤ cM d σ ∧ 2 ≤ cM d σ := by
  have hl := one_le_log_two_cB hd hσ
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hB : 0 ≤ 2 * cB d σ := by unfold cB; positivity
  have h1 : 2 * cB d σ * Real.log (2 * cB d σ) ≤ cM d σ := by
    unfold cM; push_cast
    have := Nat.le_ceil (2 * cB d σ * Real.log (2 * cB d σ))
    linarith
  refine ⟨h1, ?_, by unfold cM; omega⟩
  have : 2 * cB d σ ≤ 2 * cB d σ * Real.log (2 * cB d σ) := le_mul_of_one_le_right hB hl
  have e : 2 * cB d σ = 9240 * d * σ := by unfold cB; ring
  linarith

/-- `B (1 + ln M) ≤ M`. -/
theorem cB_log_le {d : ℕ} {σ : ℝ} (hd : 1 ≤ d) (hσ : 1 ≤ σ) :
    cB d σ * (1 + Real.log (cM d σ)) ≤ cM d σ := by
  obtain ⟨h1, -, h2⟩ := cM_ge hd hσ
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2' : (2 : ℝ) ≤ (cM d σ : ℝ) := by exact_mod_cast h2
  set t := 2 * cB d σ with ht
  set Mr : ℝ := (cM d σ : ℝ)
  have hMr : 0 < Mr := by linarith
  have htp : 0 < t := by rw [ht]; unfold cB; positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos hMr htp)
  rw [Real.log_div hMr.ne' htp.ne'] at hlog
  have hB : 0 < cB d σ := by unfold cB; positivity
  have e : cB d σ * (Mr / t) = Mr / 2 := by rw [ht]; field_simp
  have : cB d σ * Real.log Mr ≤ cB d σ * (Mr / t - 1 + Real.log t) :=
    mul_le_mul_of_nonneg_left (by linarith) hB.le
  have e2 : cB d σ * Real.log t = t * Real.log t / 2 := by rw [ht]; ring
  nlinarith

/-! ## The deterministic bound with explicit constants -/

/-- **AffineDAG lower bound on bounded-degree expanders, explicit constants.** -/
theorem affine_expander {P : (Fin 5 → Bool) → Bool} (hP : Forcing3 P) (W : Wiring n m)
    (y : Fin m → Bool) {d s : ℕ} {Δ σ : ℝ} (hd : 1 ≤ d) (hΔ : 1 ≤ Δ) (hσ : 1 ≤ σ)
    (hm1 : 1 ≤ m) (hm : (m : ℝ) ≤ Δ * n)
    (hdeg : ∀ v, (univ.filter fun q : Fin m × Fin 5 => W q.1 q.2 = v).card ≤ d)
    (hexp : ∀ T : Finset (Fin m), 1 ≤ T.card → T.card ≤ s →
      (4 * 5 - 5) * T.card < 4 * (T.biUnion fun j => univ.image fun i => W j i).card)
    (hs : (n : ℝ) ≤ σ * s) (hn : N0 d Δ σ ≤ n) {N : ℕ}
    (L : Fin N → FiniteParityClause (Fin n))
    (hL : AffRef (canonCNF (fun _ => P) (fun j k => W j k) y) L) :
    Real.exp (rate d Δ σ * n) ≤ 6 * N + 64 * m := by
  classical
  obtain ⟨dag⟩ := affRef_dag hL
  obtain ⟨finish, hfin⟩ := hL.2
  have ha := one_le_a hd
  set a : ℝ := ((1024 * (5 * d) ^ 2 : ℕ) : ℝ) ^ 2 with ha_def
  have hA : 1 ≤ Δ * a ^ 2 := by have := one_le_cA hd hΔ; unfold cA at this; exact this
  obtain ⟨hM1, hM2, hM3⟩ := cM_ge hd hσ
  have hkey := cB_log_le hd hσ
  set M := cM d σ with hMdef
  have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM3
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  set X : ℝ := 1024 * Δ * a ^ 2 * (1 + Real.log M) with hX
  have hX1 : 1024 ≤ X := by rw [hX]; nlinarith
  set h : ℕ := ⌈X⌉₊ + 1 with hhdef
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hN0 : 64 * Δ * a ^ 2 * M ^ 2 = N0 d Δ σ := by
    simp only [N0, cA, ha_def, hMdef]; ring
  have hn' : 64 * Δ * a ^ 2 * M ^ 2 ≤ n := by rw [hN0]; exact hn
  set s' := min s n with hs'def
  have hexp' : Expands W s' := fun T h1 h2 => hexp T h1 (h2.trans (min_le_left _ _))
  have hss : (n : ℝ) ≤ σ * s' := by
    rcases le_total s n with hsn | hsn
    · rw [hs'def, min_eq_left hsn]; exact hs
    · rw [hs'def, min_eq_right hsn]; nlinarith
  -- `M ≥ 9240 d σ`, hence `n ≥ 360 d σ`
  have hMM : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have hn360 : 360 * d * σ ≤ (n : ℝ) := by
    have h64 : 64 * (M : ℝ) ^ 2 ≤ 64 * Δ * a ^ 2 * M ^ 2 := by nlinarith
    nlinarith
  have hs360 : 360 * d ≤ s' := by
    have : (360 * d : ℝ) ≤ s' := by
      by_contra hc; push Not at hc
      have : σ * s' < σ * (360 * d) := mul_lt_mul_of_pos_left hc (by linarith)
      nlinarith
    exact_mod_cast this
  have hh2 : 2 ≤ h := by
    have : 0 < ⌈X⌉₊ := Nat.ceil_pos.2 (by linarith)
    omega
  have hhM : 1024 * Δ * a ^ 2 * (1 + Real.log M) ≤ ((h - 1 : ℕ) : ℝ) := by
    rw [show h - 1 = ⌈X⌉₊ by omega]; exact Nat.le_ceil X
  have hBM : ((72 * d * (4 * h + 2) : ℕ) : ℝ) * n ≤ 64 * Δ * a ^ 2 * M * s' := by
    have hc : (h : ℝ) ≤ X + 2 := by
      rw [hhdef]; push_cast; linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ X)]
    have h4 : (4 * (h : ℝ) + 2) ≤ 4106 * Δ * a ^ 2 * (1 + Real.log M) := by
      have : (4 * (h : ℝ) + 2) ≤ 4 * X + 10 := by linarith
      rw [hX] at this; nlinarith
    have hcB : cB d σ = 4620 * d * σ := rfl
    have hfac : 72 * d * σ * (4106 * Δ * a ^ 2 * (1 + Real.log M)) ≤ 64 * Δ * a ^ 2 * M := by
      have : 72 * 4106 * (d * σ * (1 + Real.log M)) ≤ 64 * M := by
        have := hkey; rw [hcB] at this; nlinarith
      nlinarith
    have hs0 : (0 : ℝ) ≤ s' := by positivity
    push_cast
    calc 72 * (d : ℝ) * (4 * h + 2) * n ≤ 72 * d * (4106 * Δ * a ^ 2 * (1 + Real.log M)) * n := by
          gcongr
      _ ≤ 72 * d * (4106 * Δ * a ^ 2 * (1 + Real.log M)) * (σ * s') := by gcongr
      _ = (72 * d * σ * (4106 * Δ * a ^ 2 * (1 + Real.log M))) * s' := by ring
      _ ≤ 64 * Δ * a ^ 2 * M * s' := by gcongr
  have hmain := dag_braun_expanding_lin hP W (by omega) hexp' hd hdeg hΔ hm M h hM3 hh2 hhM hBM
    hn' hs360 (min_le_right _ _) y L dag finish hfin (affInit_cover P W y)
  have hr : rate d Δ σ * n = n / (128 * Δ * a ^ 2 * M ^ 2) := by
    simp only [rate, cA, ha_def, hMdef]; field_simp
  rw [hr]; linarith

/-! ## Uniform random wirings -/

/-- Every `AffRef` of the canonical CNF (every 3-forcing `P`, every `y`) with `N` lines has
`exp(c n) ≤ 6N + 64m` (the body of `Statement.HardWiring`). -/
def HardW (W : Wiring n m) (c : ℝ) : Prop :=
  ∀ P : (Fin 5 → Bool) → Bool, Forcing3 P → ∀ (y : Fin m → Bool) (N : ℕ)
    (L : Fin N → FiniteParityClause (Fin n)), AffRef (canonCNF (fun _ => P) (fun j k => W j k) y) L →
      Real.exp (c * n) ≤ 6 * N + 64 * m

open Classical in
/-- **AffineDAG lower bound for uniformly random wirings, explicit constants.** -/
theorem affine_random {Δ : ℝ} (hΔ : 1 ≤ Δ) (hm : (m : ℝ) ≤ Δ * n) (hm1 : 1 ≤ m) {d : ℕ}
    (hd : 20 * Real.exp 1 * Δ ≤ d + 1) (hn : N0 d Δ (128 * Kc Δ ^ 4) ≤ n) :
    ((univ.filter fun W : Wiring n m => ¬ HardW W (rate d Δ (128 * Kc Δ ^ 4))).card : ℝ) ≤
      (128 * Kc Δ ^ 4 / n + n * Real.exp 1 * (1 / 2) ^ (d + 1)) * Fintype.card (Wiring n m) := by
  have hK := one_le_Kc hΔ
  have hK4 : 1 ≤ Kc Δ ^ 4 := one_le_pow₀ hK
  have hd₁ : 1 ≤ d := by
    have h2 : (2 : ℝ) < d + 1 := by
      have := Real.add_one_le_exp (1 : ℝ); nlinarith
    have : (1 : ℝ) < d := by linarith
    exact_mod_cast this.le
  set σ : ℝ := 128 * Kc Δ ^ 4 with hσdef
  have hσ : 1 ≤ σ := by rw [hσdef]; linarith
  -- `n ≥ 64 M ≥ 64 σ`
  obtain ⟨-, hM2, -⟩ := cM_ge hd₁ hσ
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd₁
  have hnσ : 64 * σ ≤ (n : ℝ) := by
    have hA := one_le_cA hd₁ hΔ
    have hM0 : σ ≤ (cM d σ : ℝ) := by nlinarith
    have : (cM d σ : ℝ) ≤ (cM d σ : ℝ) ^ 2 := by nlinarith
    have : 64 * (cM d σ : ℝ) ^ 2 ≤ N0 d Δ σ := by unfold N0; nlinarith
    nlinarith
  set s := ⌊(n : ℝ) / (64 * Kc Δ ^ 4)⌋₊ with hsdef
  have hpos : (0 : ℝ) < 64 * Kc Δ ^ 4 := by positivity
  have hsn : 64 * Kc Δ ^ 4 * s ≤ n := by
    have := Nat.floor_le (show (0 : ℝ) ≤ n / (64 * Kc Δ ^ 4) by positivity)
    rw [le_div_iff₀ hpos] at this; linarith
  have hns : (n : ℝ) ≤ σ * s := by
    have h1 := Nat.lt_floor_add_one ((n : ℝ) / (64 * Kc Δ ^ 4))
    rw [← hsdef, div_lt_iff₀ hpos] at h1
    have hs1 : (1 : ℝ) ≤ s := by
      have : (1 : ℝ) ≤ (n : ℝ) / (64 * Kc Δ ^ 4) := by
        rw [le_div_iff₀ hpos]; nlinarith
      exact_mod_cast Nat.le_floor (by exact_mod_cast this)
    rw [hσdef]; nlinarith
  have hn40 : 40 ≤ n := by
    have : (40 : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hsub : (univ.filter fun W : Wiring n m => ¬ HardW W (rate d Δ σ)) ⊆
      (univ.filter fun S : Wiring n m => ¬ Expands S s) ∪
        (univ.filter fun S : Wiring n m => ¬ HeavyOK S 1 d) := by
    intro S hS
    simp only [mem_filter, mem_univ, true_and, mem_union] at hS ⊢
    by_contra hc
    push Not at hc
    apply hS
    intro P hP y N L hL
    have hdeg : ∀ v, (univ.filter fun q : Fin m × Fin 5 => S q.1 q.2 = v).card ≤ d := by
      intro v
      have := hc.2 {v} (by simp)
      have e : slots (k := 5) S {v} = univ.filter fun q : Fin m × Fin 5 => S q.1 q.2 = v := by
        ext q; simp [slots]
      rwa [e] at this
    exact affine_expander hP S y hd₁ hΔ hσ hm1 hm hdeg (fun T h1 h2 => hc.1 T h1 h2) hns hn L hL
  refine (Nat.cast_le.2 ((card_le_card hsub).trans (card_union_le _ _))).trans ?_
  push_cast
  have hE := card_not_expands_le hΔ hm (by omega) hsn
  have hH := card_not_heavy_le (m := m) hn40 (a := 1) (L := d) (by omega)
  have hT := heavy_term hΔ hm (by omega) (a := 1) (ℓ := d + 1) (Λ := d + 1) le_rfl (by omega)
    (by exact_mod_cast hd)
  simp only [Nat.cast_one, div_one, pow_one] at hT
  have hW : (0 : ℝ) ≤ Fintype.card (Wiring n m) := by positivity
  have hH' : ((univ.filter fun S : Wiring n m => ¬ HeavyOK S 1 d).card : ℝ) ≤
      n * Real.exp 1 * (1 / 2) ^ (d + 1) * Fintype.card (Wiring n m) := by
    refine hH.trans ?_
    simp only [Nat.cast_one] at hT ⊢
    exact mul_le_mul_of_nonneg_right hT hW
  calc _ ≤ 128 * Kc Δ ^ 4 / n * Fintype.card (Wiring n m) +
        n * Real.exp 1 * (1 / 2) ^ (d + 1) * Fintype.card (Wiring n m) := add_le_add hE hH'
    _ = _ := by ring

/-! ## From `exp(r n) ≤ 6S + 64m` to `S ≥ exp(r n / 2)` -/

theorem size_of_bound {r Δ : ℝ} {S : ℕ} (hΔ : 1 ≤ Δ) (hn : 1 ≤ n) (hm : (m : ℝ) ≤ Δ * n)
    (hb : Real.exp (r * n) ≤ 6 * S + 64 * m) (hy : Real.log (128 * Δ * n) + 6 ≤ r * n) :
    Real.exp (r * n / 2) ≤ S := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < 128 * Δ * n := by positivity
  have h1 : 128 * Δ * n ≤ Real.exp (r * n) := by
    calc 128 * Δ * n = Real.exp (Real.log (128 * Δ * n)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp (r * n) := Real.exp_le_exp.2 (by linarith)
  have h12 : (12 : ℝ) ≤ Real.exp (r * n / 2) := by
    have hl : 0 ≤ Real.log (128 * Δ * n) := Real.log_nonneg (by nlinarith)
    have : (3 : ℝ) ≤ r * n / 2 := by linarith
    have h5 : Real.exp 3 ≤ Real.exp (r * n / 2) := Real.exp_le_exp.2 this
    have : (12 : ℝ) ≤ Real.exp 3 := by
      have h := Real.exp_one_gt_d9
      have e : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      nlinarith
    linarith
  have hsq : Real.exp (r * n) = Real.exp (r * n / 2) * Real.exp (r * n / 2) := by
    rw [← Real.exp_add]; ring_nf
  have hS : Real.exp (r * n) ≤ 12 * S := by nlinarith
  nlinarith [Real.exp_pos (r * n / 2)]

/-! ## (a) Bounded-degree expanders -/

/-- The threshold of the expander corollary. -/
noncomputable def NExp (d : ℕ) (Δ σ : ℝ) : ℕ :=
  ⌈max (N0 d Δ σ) (2 * (Real.log (256 * Δ / rate d Δ σ) + 5) / rate d Δ σ)⌉₊

theorem rate_pos {d : ℕ} {Δ σ : ℝ} (hd : 1 ≤ d) (hΔ : 1 ≤ Δ) : 0 < rate d Δ σ := by
  have := one_le_cA hd hΔ
  unfold rate
  have : (0 : ℝ) < (cM d σ : ℝ) ^ 2 := by
    have : 0 < cM d σ := by unfold cM; omega
    positivity
  have : (0 : ℝ) < 128 * cA d Δ * (cM d σ : ℝ) ^ 2 := by positivity
  positivity

theorem affine_expander_asymp {P : (Fin 5 → Bool) → Bool} (hP : Forcing3 P) (W : Wiring n m)
    (y : Fin m → Bool) {d s : ℕ} {Δ σ : ℝ} (hd : 1 ≤ d) (hΔ : 1 ≤ Δ) (hσ : 1 ≤ σ)
    (hm1 : 1 ≤ m) (hm : (m : ℝ) ≤ Δ * n)
    (hdeg : ∀ v, (univ.filter fun q : Fin m × Fin 5 => W q.1 q.2 = v).card ≤ d)
    (hexp : ∀ T : Finset (Fin m), 1 ≤ T.card → T.card ≤ s →
      (4 * 5 - 5) * T.card < 4 * (T.biUnion fun j => univ.image fun i => W j i).card)
    (hs : (n : ℝ) ≤ σ * s) (hn : NExp d Δ σ ≤ n) {N : ℕ}
    (L : Fin N → FiniteParityClause (Fin n))
    (hL : AffRef (canonCNF (fun _ => P) (fun j k => W j k) y) L) :
    Real.exp (rate d Δ σ / 2 * n) ≤ N := by
  have hr := rate_pos (σ := σ) hd hΔ
  set r := rate d Δ σ with hrdef
  have hn' : max (N0 d Δ σ) (2 * (Real.log (256 * Δ / r) + 5) / r) ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hN0 : N0 d Δ σ ≤ n := (le_max_left _ _).trans hn'
  have hN1 : 2 * (Real.log (256 * Δ / r) + 5) / r ≤ n := (le_max_right _ _).trans hn'
  have hb := affine_expander hP W y hd hΔ hσ hm1 hm hdeg hexp hs hN0 L hL
  have hnpos : (1 : ℝ) ≤ n := by
    have := hd; have hA := one_le_cA hd hΔ
    obtain ⟨-, -, hM⟩ := cM_ge hd hσ
    have : (2 : ℝ) ≤ cM d σ := by exact_mod_cast hM
    have : 1 ≤ N0 d Δ σ := by unfold N0; nlinarith
    linarith
  have hn1 : 1 ≤ n := by exact_mod_cast hnpos
  -- tangent: `log n ≤ r n / 2 − 1 + log (2 / r)`
  have htan : Real.log n ≤ r * n / 2 - 1 + Real.log (2 / r) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < r * n / 2 by positivity)
    have e : Real.log (r * n / 2) = Real.log n - Real.log (2 / r) := by
      rw [show r * n / 2 = n / (2 / r) by field_simp, Real.log_div (by positivity) (by positivity)]
    linarith
  have hy : Real.log (128 * Δ * n) + 6 ≤ r * n := by
    rw [Real.log_mul (by positivity) (by positivity)]
    have e : Real.log (256 * Δ / r) = Real.log (128 * Δ) + Real.log (2 / r) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp; ring
    have : 2 * (Real.log (256 * Δ / r) + 5) ≤ r * n := by
      rwa [div_le_iff₀ hr, mul_comm (n : ℝ)] at hN1
    linarith
  have := size_of_bound hΔ hn1 hm hb hy
  rwa [show r / 2 * n = r * n / 2 by ring]

/-! ## (b) Uniform random wirings, `d₀ = 2(⌊log₂ n⌋ + 1) + ⌈55Δ⌉` -/

/-- `d₀(n) = 2(⌊log₂ n⌋ + 1) + ⌈55 Δ⌉`. -/
noncomputable def d0 (Δ : ℝ) (n : ℕ) : ℕ := 2 * (Nat.log 2 n + 1) + ⌈55 * Δ⌉₊

/-- `μ = 36960 σ (ln(36960 σ) + 1) + 3`, `σ = 128 K⁴`. -/
noncomputable def muR (Δ : ℝ) : ℝ :=
  36960 * (128 * Kc Δ ^ 4) * (Real.log (36960 * (128 * Kc Δ ^ 4)) + 1) + 3

/-- `Γ = 128 Δ 25600⁴ 4⁸ μ²`. -/
noncomputable def GamR (Δ : ℝ) : ℝ := 128 * Δ * 25600 ^ 4 * 4 ^ 8 * muR Δ ^ 2

/-- The rate of the random corollary, `1 / (2Γ)`. -/
noncomputable def cRand (Δ : ℝ) : ℝ := 1 / (2 * GamR Δ)

/-- The threshold of the random corollary. -/
noncomputable def NRand (Δ : ℝ) : ℕ :=
  max (max ⌈(GamR Δ * (Real.log (128 * Δ) + 7) * 260 ^ 13) ^ ((20 : ℝ) / 19)⌉₊
    ⌈Real.exp (3 + 50 * Δ)⌉₊) ⌈2 * (128 * Kc Δ ^ 4 + 3)⌉₊

/-- Every `AffRef` (every 3-forcing `P`, every `y`) has at least `exp(e)` lines. -/
def SizeW (W : Wiring n m) (e : ℝ) : Prop :=
  ∀ P : (Fin 5 → Bool) → Bool, Forcing3 P → ∀ (y : Fin m → Bool) (N : ℕ)
    (L : Fin N → FiniteParityClause (Fin n)), AffRef (canonCNF (fun _ => P) (fun j k => W j k) y) L →
      Real.exp e ≤ N

theorem one_le_muR {Δ : ℝ} (hΔ : 1 ≤ Δ) : 1 ≤ muR Δ := by
  have hK := one_le_pow₀ (n := 4) (one_le_Kc hΔ)
  have hl : 0 ≤ Real.log (36960 * (128 * Kc Δ ^ 4)) := Real.log_nonneg (by nlinarith)
  unfold muR; nlinarith

theorem one_le_GamR {Δ : ℝ} (hΔ : 1 ≤ Δ) : 1 ≤ GamR Δ := by
  have := one_le_muR hΔ
  have : 1 ≤ muR Δ ^ 2 := one_le_pow₀ this
  unfold GamR; nlinarith

theorem d0_le {Δ : ℝ} (hΔ : 1 ≤ Δ) (hn : 1 ≤ n) (hu : 3 + 50 * Δ ≤ Real.log n) :
    (d0 Δ n : ℝ) ≤ 4 * Real.log n := by
  have h2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h2' : ((2 : ℝ) ^ Nat.log 2 n) ≤ n := by exact_mod_cast h2
  have hL : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2'
  have hl2 := Real.log_two_gt_d9
  have hL' : (Nat.log 2 n : ℝ) * 0.6931471803 ≤ Real.log n := by
    have : (0 : ℝ) ≤ Nat.log 2 n := by positivity
    nlinarith
  have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 55 * Δ by linarith)
  unfold d0; push_cast
  linarith

theorem frac_le {Δ : ℝ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.exp 1 * (1 / 2) ^ (d0 Δ n + 1) ≤ 3 / n := by
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hlt' : (n : ℝ) ≤ 2 ^ (Nat.log 2 n + 1) := by exact_mod_cast hlt.le
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (1 / 2 : ℝ) ^ (d0 Δ n + 1) ≤ (1 / 2) ^ (2 * (Nat.log 2 n + 1)) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold d0; omega)
  have e : ((1 / 2 : ℝ) ^ (2 * (Nat.log 2 n + 1))) = 1 / ((2 : ℝ) ^ (Nat.log 2 n + 1)) ^ 2 := by
    rw [pow_mul, one_div_pow, one_div_pow, ← pow_mul, ← pow_mul, mul_comm]
  have hq : (1 / 2 : ℝ) ^ (d0 Δ n + 1) ≤ 1 / (n : ℝ) ^ 2 := by
    refine hp.trans (le_of_eq_of_le e ?_)
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hlt' 2)
  have he := Real.exp_one_lt_d9
  have h0 : (0 : ℝ) ≤ n * Real.exp 1 := by positivity
  calc (n : ℝ) * Real.exp 1 * (1 / 2) ^ (d0 Δ n + 1) ≤ n * Real.exp 1 * (1 / (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hq h0
    _ = Real.exp 1 / n := by field_simp
    _ ≤ 3 / n := by gcongr; linarith

theorem rate_le {d : ℕ} {Δ u : ℝ} (hd : 1 ≤ d) (hΔ : 1 ≤ Δ) (hu : 1 ≤ u) (hdu : (d : ℝ) ≤ 4 * u) :
    128 * cA d Δ * (cM d (128 * Kc Δ ^ 4) : ℝ) ^ 2 ≤ GamR Δ * u ^ 12 := by
  set σ : ℝ := 128 * Kc Δ ^ 4 with hσ
  have hK := one_le_pow₀ (n := 4) (one_le_Kc hΔ)
  have hσ1 : 1 ≤ σ := by rw [hσ]; linarith
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) ≤ d := by linarith
  -- `A ≤ Δ 25600⁴ 4⁸ u⁸`
  have hA : cA d Δ ≤ Δ * 25600 ^ 4 * 4 ^ 8 * u ^ 8 := by
    have e : cA d Δ = Δ * 25600 ^ 4 * (d : ℝ) ^ 8 := by unfold cA; push_cast; ring
    rw [e]
    have : (d : ℝ) ^ 8 ≤ (4 * u) ^ 8 := pow_le_pow_left₀ hd0 hdu 8
    have e2 : (4 * u) ^ 8 = 4 ^ 8 * u ^ 8 := by ring
    rw [e2] at this
    have hc : (0 : ℝ) ≤ Δ * 25600 ^ 4 := by positivity
    nlinarith
  -- `M ≤ μ u²`
  have hM : (cM d σ : ℝ) ≤ muR Δ * u ^ 2 := by
    have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * cB d σ * Real.log (2 * cB d σ) by
      have := one_le_log_two_cB hd hσ1
      have : 0 ≤ cB d σ := by unfold cB; positivity
      positivity)
    have hM1 : (cM d σ : ℝ) ≤ 2 * cB d σ * Real.log (2 * cB d σ) + 3 := by
      unfold cM; push_cast; linarith
    have h2B : 2 * cB d σ ≤ 36960 * σ * u := by unfold cB; nlinarith
    have hBpos : 0 < 2 * cB d σ := by unfold cB; positivity
    have hlog1 := one_le_log_two_cB hd hσ1
    have hLσ : 0 ≤ Real.log (36960 * σ) := Real.log_nonneg (by nlinarith)
    have hlog : Real.log (2 * cB d σ) ≤ (Real.log (36960 * σ) + 1) * u := by
      have h1 : Real.log (2 * cB d σ) ≤ Real.log (36960 * σ * u) := Real.log_le_log hBpos h2B
      rw [Real.log_mul (x := 36960 * σ) (y := u) (by linarith) (by linarith)] at h1
      have h3 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (by linarith)
      nlinarith
    have hx : 2 * cB d σ * Real.log (2 * cB d σ) ≤
        36960 * σ * u * ((Real.log (36960 * σ) + 1) * u) := by
      apply mul_le_mul h2B hlog (by linarith) (by positivity)
    unfold muR; rw [← hσ]
    nlinarith
  have hM0 : (0 : ℝ) ≤ (cM d σ : ℝ) := by positivity
  have hM2 : (cM d σ : ℝ) ^ 2 ≤ (muR Δ * u ^ 2) ^ 2 := pow_le_pow_left₀ hM0 hM 2
  have hA0 : 0 ≤ cA d Δ := by have := one_le_cA hd hΔ; linarith
  calc 128 * cA d Δ * (cM d σ : ℝ) ^ 2 ≤ 128 * (Δ * 25600 ^ 4 * 4 ^ 8 * u ^ 8) *
        (muR Δ * u ^ 2) ^ 2 := by gcongr
    _ = GamR Δ * u ^ 12 := by unfold GamR; ring

theorem thr {Δ : ℝ} (hΔ : 1 ≤ Δ) (hn : NRand Δ ≤ n) :
    3 + 50 * Δ ≤ Real.log n ∧
      GamR Δ * (Real.log (128 * Δ) + 7) * Real.log n ^ 13 ≤ n ∧
      2 * (128 * Kc Δ ^ 4 + 3) ≤ n ∧ 1 ≤ n := by
  have hn' : ((NRand Δ : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  unfold NRand at hn'
  push_cast at hn'
  set X := GamR Δ * (Real.log (128 * Δ) + 7) * 260 ^ 13 with hX
  have h1 : X ^ ((20 : ℝ) / 19) ≤ n :=
    (Nat.le_ceil _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hn'))
  have h2 : Real.exp (3 + 50 * Δ) ≤ n :=
    (Nat.le_ceil _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hn'))
  have h3 : 2 * (128 * Kc Δ ^ 4 + 3) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans ((le_max_right _ _).trans hn')
  have hG := one_le_GamR hΔ
  have hl128 : 0 ≤ Real.log (128 * Δ) := Real.log_nonneg (by linarith)
  have hX1 : 1 ≤ X := by
    rw [hX]
    have : (1 : ℝ) ≤ 260 ^ 13 := by norm_num
    have : 1 ≤ GamR Δ * (Real.log (128 * Δ) + 7) := by nlinarith
    nlinarith
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) h2
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ n := by
      have := Real.add_one_le_exp (3 + 50 * Δ); linarith
    exact_mod_cast this
  refine ⟨?_, ?_, h3, hn1⟩
  · rw [← Real.log_exp (3 + 50 * Δ)]; exact Real.log_le_log (Real.exp_pos _) h2
  · have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
    have hlog : Real.log n ≤ (n : ℝ) ^ ((1 : ℝ) / 260) / (1 / 260) :=
      Real.log_le_rpow_div hnpos.le (by norm_num)
    have hlog' : Real.log n ≤ 260 * (n : ℝ) ^ ((1 : ℝ) / 260) := by
      rw [div_div_eq_mul_div, div_one] at hlog; linarith
    have hp : Real.log n ^ 13 ≤ 260 ^ 13 * (n : ℝ) ^ ((1 : ℝ) / 20) := by
      have := pow_le_pow_left₀ hlog0 hlog' 13
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 260)), ← Real.rpow_mul hnpos.le]
        at this
      norm_num at this ⊢; linarith
    have hXn : X ≤ (n : ℝ) ^ ((19 : ℝ) / 20) := by
      have := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 19 / 20 by norm_num)
      rwa [← Real.rpow_mul (by positivity), show (20 : ℝ) / 19 * (19 / 20) = 1 by norm_num,
        Real.rpow_one] at this
    have hsplit : (n : ℝ) = (n : ℝ) ^ ((19 : ℝ) / 20) * (n : ℝ) ^ ((1 : ℝ) / 20) := by
      rw [← Real.rpow_add hnpos]; norm_num
    have hc : 0 ≤ GamR Δ * (Real.log (128 * Δ) + 7) := by positivity
    have hr0 : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := by positivity
    calc GamR Δ * (Real.log (128 * Δ) + 7) * Real.log n ^ 13
        ≤ GamR Δ * (Real.log (128 * Δ) + 7) * (260 ^ 13 * (n : ℝ) ^ ((1 : ℝ) / 20)) :=
          mul_le_mul_of_nonneg_left hp hc
      _ = X * (n : ℝ) ^ ((1 : ℝ) / 20) := by rw [hX]; ring
      _ ≤ (n : ℝ) ^ ((19 : ℝ) / 20) * (n : ℝ) ^ ((1 : ℝ) / 20) :=
          mul_le_mul_of_nonneg_right hXn hr0
      _ = n := hsplit.symm

open Classical in
/-- **(b)** All but a `(128K⁴ + 3)/n ≤ 1/2` fraction of the uniform wirings have every
AffineDAG refutation of size `≥ exp(c n / ln¹² n)`, `c = 1/(2Γ)`, for `n ≥ NRand Δ`. -/
theorem affine_random_asymp {Δ : ℝ} (hΔ : 1 ≤ Δ) (hn : NRand Δ ≤ n) (hm1 : 1 ≤ m)
    (hm : (m : ℝ) ≤ Δ * n) :
    ((univ.filter fun W : Wiring n m => ¬ SizeW W (cRand Δ * n / Real.log n ^ 12)).card : ℝ) ≤
      (128 * Kc Δ ^ 4 + 3) / n * Fintype.card (Wiring n m) ∧
      (128 * Kc Δ ^ 4 + 3) / n ≤ 1 / 2 := by
  obtain ⟨hu, hX, h2, hn1⟩ := thr hΔ hn
  set u := Real.log n with hudef
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hu1 : 1 ≤ u := by linarith
  set d := d0 Δ n with hddef
  have hd1 : 1 ≤ d := by rw [hddef]; unfold d0; omega
  have hdu := d0_le hΔ hn1 hu
  rw [← hddef] at hdu
  have hd : 20 * Real.exp 1 * Δ ≤ d + 1 := by
    have he := Real.exp_one_lt_d9
    have hc := Nat.le_ceil (55 * Δ)
    have : ((⌈55 * Δ⌉₊ : ℕ) : ℝ) ≤ d := by rw [hddef]; unfold d0; push_cast; linarith
    nlinarith
  have hG := one_le_GamR hΔ
  have hl128 : 0 ≤ Real.log (128 * Δ) := Real.log_nonneg (by linarith)
  have hrate := rate_le hd1 hΔ hu1 hdu
  have hu12 : 0 < u ^ 12 := by positivity
  have hGu : GamR Δ * u ^ 12 ≤ GamR Δ * (Real.log (128 * Δ) + 7) * u ^ 13 := by
    have : u ^ 12 ≤ (Real.log (128 * Δ) + 7) * u ^ 13 := by
      have : u ^ 12 ≤ u ^ 13 := pow_le_pow_right₀ hu1 (by norm_num)
      nlinarith
    nlinarith
  have hN0 : N0 d Δ (128 * Kc Δ ^ 4) ≤ n := by
    have : N0 d Δ (128 * Kc Δ ^ 4) = 128 * cA d Δ * (cM d (128 * Kc Δ ^ 4) : ℝ) ^ 2 / 2 := by
      unfold N0; ring
    rw [this]; linarith
  have hcard := affine_random hΔ hm hm1 hd hN0
  have hfr := frac_le (Δ := Δ) hn1
  rw [← hddef] at hfr
  have hpos : 0 < 128 * cA d Δ * (cM d (128 * Kc Δ ^ 4) : ℝ) ^ 2 := by
    have := one_le_cA hd1 hΔ
    have : 0 < cM d (128 * Kc Δ ^ 4) := by unfold cM; omega
    positivity
  have hsub : (univ.filter fun W : Wiring n m => ¬ SizeW W (cRand Δ * n / u ^ 12)) ⊆
      univ.filter fun W : Wiring n m => ¬ HardW W (rate d Δ (128 * Kc Δ ^ 4)) := by
    intro W hW
    simp only [mem_filter, mem_univ, true_and] at hW ⊢
    intro hH
    apply hW
    intro P hP y N L hL
    have hb := hH P hP y N L hL
    set r := rate d Δ (128 * Kc Δ ^ 4) with hr
    have hr1 : 1 / (GamR Δ * u ^ 12) ≤ r := by
      rw [hr, rate]; exact one_div_le_one_div_of_le hpos hrate
    have hrn : n / (GamR Δ * u ^ 12) ≤ r * n := by
      rw [div_eq_mul_one_div, mul_comm]; exact mul_le_mul_of_nonneg_right hr1 (by positivity)
    have hbig : (Real.log (128 * Δ) + 7) * u ≤ n / (GamR Δ * u ^ 12) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have hy : Real.log (128 * Δ * n) + 6 ≤ r * n := by
      rw [Real.log_mul (by positivity) (by positivity), ← hudef]
      nlinarith
    have hS := size_of_bound hΔ hn1 hm hb hy
    refine le_trans (Real.exp_le_exp.2 ?_) hS
    rw [cRand]
    have : 1 / (2 * GamR Δ) * n / u ^ 12 = n / (GamR Δ * u ^ 12) / 2 := by field_simp
    rw [this]; linarith
  refine ⟨?_, ?_⟩
  · refine (Nat.cast_le.2 (card_le_card hsub)).trans (hcard.trans ?_)
    have hW : (0 : ℝ) ≤ Fintype.card (Wiring n m) := by positivity
    apply mul_le_mul_of_nonneg_right _ hW
    rw [add_div]; linarith
  · rw [div_le_iff₀ (by positivity)]; linarith

theorem expander_exists {d : ℕ} {Δ σ : ℝ} (hd : 1 ≤ d) (hΔ : 1 ≤ Δ) (hσ : 1 ≤ σ) :
    ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ (m : ℕ) (W : Wiring n m) (s : ℕ), 1 ≤ m →
      (m : ℝ) ≤ Δ * n →
      (∀ v, (univ.filter fun q : Fin m × Fin 5 => W q.1 q.2 = v).card ≤ d) →
      (∀ T : Finset (Fin m), 1 ≤ T.card → T.card ≤ s →
        (4 * 5 - 5) * T.card < 4 * (T.biUnion fun j => univ.image fun i => W j i).card) →
      (n : ℝ) ≤ σ * s → SizeW W (c * n) := by
  refine ⟨rate d Δ σ / 2, by have := rate_pos (σ := σ) hd hΔ; positivity, NExp d Δ σ,
    fun n hn m W s hm1 hm hdeg hexp hs P hP y N L hL => ?_⟩
  exact affine_expander_asymp hP W y hd hΔ hσ hm1 hm hdeg hexp hs hn L hL

open Classical in
theorem random_exists {Δ : ℝ} (hΔ : 1 ≤ Δ) :
    ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Δ * n →
      ((univ.filter fun W : Wiring n m => ¬ SizeW W (c * n / Real.log n ^ 12)).card : ℝ) ≤
        1 / 2 * Fintype.card (Wiring n m) := by
  refine ⟨cRand Δ, by have := one_le_GamR hΔ; unfold cRand; positivity, NRand Δ,
    fun n hn m hm1 hm => ?_⟩
  obtain ⟨h1, h2⟩ := affine_random_asymp hΔ hn hm1 hm
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))

end StatementProof
