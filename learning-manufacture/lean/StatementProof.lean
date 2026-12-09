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

end StatementProof
