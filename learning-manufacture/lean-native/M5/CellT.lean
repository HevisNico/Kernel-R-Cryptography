import M5.CellBand
import M5.SkewT

/-! # M5c: one cell of a lesson with the sharp skewed timing `TimingT`

`TimingT Λ` is `TimingL Λ` whose skewed case states the FIRE lower bound as a date `T` (the
superposed drive is provably below the level until `T`) and measures late pulses from `T`.
`TimingL Λ → TimingT Λ` (`TimingT.of_timingL`), so every certificate of the old form is one of the
new form; the new form is what a tight, structure-aware window certificate can actually meet
(the old form loses `T_true - (min a + lo)`, up to `0.15` at the read-out). -/

namespace RecursiveLearning.Native.M4
open KernelR.Hybrid Set RecursiveLearning.Native RecursiveLearning.Native.Batch
  RecursiveLearning.Native.Lesson RecursiveLearning.Native.M4.Skew

/-- How a cell's batch is timed, with late allowance `Λ`, sharp skewed case. -/
inductive TimingT (Λ Λw : ℝ) (nl : ℕ) (level : ℝ) (S : Finset Port) (a : Port → ℝ) (W0 W1 : ℝ)
    (score : ℝ) (gain : Port → ℝ) (fires : Bool) : Prop
  | empty : S = ∅ → TimingT Λ Λw nl level S a W0 W1 score gain fires
  | same (t lo hi : ℝ) : (∀ q ∈ S, a q = t) →
      (fires = true → 0 ≤ lo ∧ lo ≤ 1 ∧ 0 ≤ hi ∧ hi ≤ 1 ∧
        1 / 10 + 1 / 10000 + score * response lo < level ∧
        level ≤ 1 / 10 + score * response hi ∧
        W0 ≤ t + lo ∧ t + hi ≤ W1) →
      TimingT Λ Λw nl level S a W0 W1 score gain fires
  | skew (p0 : Port) (hi T : ℝ) : fires = true → p0 ∈ S →
      (∃ p ∈ S, a p + 1 / 20 ≤ T) → (∀ p ∈ S, T - a p ≤ 1) → 0 ≤ hi → hi ≤ 1 →
      1 / 10 + 1 / 10000 + ∑ p ∈ S, gain p * R (T - a p) < level →
      level ≤ 1 / 10 + ∑ p ∈ S, gain p * R (a p0 + hi - a p) →
      (∀ p ∈ S, a p0 + hi < a p + 6 / 5) → (∀ p ∈ S, a p ≤ T + Λ) →
      (S.filter (fun p => T < a p + 1 / 20)).card ≤ nl →
      W0 ≤ T → a p0 + hi ≤ W1 →
      TimingT Λ Λw nl level S a W0 W1 score gain fires
  /-- The skewed case without a leading pulse, allowance `Λw`. -/
  | skewW (p0 : Port) (hi T : ℝ) : fires = true → p0 ∈ S →
      (∀ p ∈ S, T - a p ≤ 1) → 0 ≤ hi → hi ≤ 1 →
      1 / 10 + 1 / 10000 + ∑ p ∈ S, gain p * R (T - a p) < level →
      level ≤ 1 / 10 + ∑ p ∈ S, gain p * R (a p0 + hi - a p) →
      (∀ p ∈ S, a p0 + hi < a p + 6 / 5) → (∀ p ∈ S, a p ≤ T + Λw) →
      (S.filter (fun p => T < a p + 1 / 20)).card ≤ nl →
      W0 ≤ T → a p0 + hi ≤ W1 →
      TimingT Λ Λw nl level S a W0 W1 score gain fires

/-- **The old timing form implies the sharp one.** -/
theorem TimingT.of_timingL {Λ Λw level W0 W1 score : ℝ} {nl : ℕ} {S : Finset Port} {a gain : Port → ℝ}
    {fires : Bool} (hscore : score = ∑ p ∈ S, gain p) (gpos : ∀ p, 0 ≤ gain p) (hnl : S.card ≤ nl)
    (h : TimingL Λ level S a W0 W1 score gain fires) : TimingT Λ Λw nl level S a W0 W1 score gain fires := by
  cases h with
  | empty hS => exact .empty hS
  | same t lo hi ht lat => exact .same t lo hi ht lat
  | skew p0 lo hi hf hp0 l0 l1 h0 h1 below above H1 H2 w0 w1 =>
    obtain ⟨pm, hpm, hmin⟩ := S.exists_min_image a ⟨p0, hp0⟩
    refine .skew p0 hi (a pm + lo) hf hp0 ⟨pm, hpm, by linarith⟩
      (fun p hp => by linarith [hmin p hp]) h0 h1 ?_ ?_ H1 (fun p hp => H2 p hp pm hpm)
      ((Finset.card_filter_le _ _).trans hnl) (w0 pm hpm) w1
    · have : ∑ p ∈ S, gain p * R (a pm + lo - a p) ≤ score * response lo := by
        rw [hscore, Finset.sum_mul]
        refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (gpos p)
        have := hmin p hp
        calc R (a pm + lo - a p) ≤ R lo := R_mono_le_one (by linarith) l1
          _ = response lo := R_pulse (by linarith) l1
      linarith
    · have one : gain p0 * R (a p0 + hi - a p0) ≤ ∑ p ∈ S, gain p * R (a p0 + hi - a p) :=
        Finset.single_le_sum (f := fun p => gain p * R (a p0 + hi - a p))
          (fun p _ => mul_nonneg (gpos p) (R_nonneg _)) hp0
      rw [show a p0 + hi - a p0 = hi by ring, R_pulse h0 h1] at one
      linarith

/-- **Named obligation, sharp form**: the skewed FIRE step at a carried recovery `≤ bHi`. -/
def SkewedFireStepBandT (Λ bHi : ℝ) : Prop :=
  ∀ {θ : Fin 1 → Parameters} {level rest hi T : ℝ} {s : Snapshot 1} {S : Finset Port}
    {a : Port → ℝ} {p0 : Port},
    @PhysicalBox 1 θ (3 / 1000) → BatchConfig θ level → InRelativeBox (3 / 1000) 1 level →
    (∀ p, InRelativeBox (3 / 1000) (2 / 25) ((θ 0).thresholds.error p) ∧
      InRelativeBox (3 / 1000) (1 / 200) ((θ 0).thresholds.auxReady p)) →
    RestState θ s →
    (7 / 100 ≤ s.x 0 .b ∧ s.x 0 .b ≤ bHi) →
    s.pending = arrivalQueue S a → p0 ∈ S → (∀ p ∈ S, s.time ≤ a p ∧ a p + 24 ≤ rest) →
    (∃ p ∈ S, a p + 1 / 20 ≤ T) → (∀ p ∈ S, T - a p ≤ 1) → 0 ≤ hi → hi ≤ 1 →
    1 / 10 + 1 / 10000 + ∑ p ∈ S, Real.exp (s.x 0 (.z p)) * R (T - a p) < level →
    level ≤ 1 / 10 + ∑ p ∈ S, Real.exp (s.x 0 (.z p)) * R (a p0 + hi - a p) →
    (∀ p ∈ S, a p0 + hi < a p + 6 / 5) → (∀ p ∈ S, a p ≤ T + Λ) →
    ∃ u tf count, Reach θ s u [tf] count ∧ RestState θ u ∧ u.time = rest ∧ u.pending = [] ∧
      (∀ q, u.x 0 (.z q) = s.x 0 (.z q)) ∧ T < tf ∧ tf ≤ a p0 + hi ∧
      s.x 0 .b ≤ u.x 0 .b ∧ u.x 0 .b ≤ s.x 0 .b + (S.card : ℝ) / 10 ∧
      u.x 0 .b ≤ s.x 0 .b + ((S.filter (fun p => T < a p + 1 / 20)).card : ℝ) / 10

/-- **Named obligation, sharp form without a leading pulse.** -/
def SkewedFireStepBandW (Λ bHi : ℝ) : Prop :=
  ∀ {θ : Fin 1 → Parameters} {level rest hi T : ℝ} {s : Snapshot 1} {S : Finset Port}
    {a : Port → ℝ} {p0 : Port},
    @PhysicalBox 1 θ (3 / 1000) → BatchConfig θ level → InRelativeBox (3 / 1000) 1 level →
    (∀ p, InRelativeBox (3 / 1000) (2 / 25) ((θ 0).thresholds.error p) ∧
      InRelativeBox (3 / 1000) (1 / 200) ((θ 0).thresholds.auxReady p)) →
    RestState θ s →
    (7 / 100 ≤ s.x 0 .b ∧ s.x 0 .b ≤ bHi) →
    s.pending = arrivalQueue S a → p0 ∈ S → (∀ p ∈ S, s.time ≤ a p ∧ a p + 24 ≤ rest) →
    (∀ p ∈ S, T - a p ≤ 1) → 0 ≤ hi → hi ≤ 1 →
    1 / 10 + 1 / 10000 + ∑ p ∈ S, Real.exp (s.x 0 (.z p)) * R (T - a p) < level →
    level ≤ 1 / 10 + ∑ p ∈ S, Real.exp (s.x 0 (.z p)) * R (a p0 + hi - a p) →
    (∀ p ∈ S, a p0 + hi < a p + 6 / 5) → (∀ p ∈ S, a p ≤ T + Λ) →
    ∃ u tf count, Reach θ s u [tf] count ∧ RestState θ u ∧ u.time = rest ∧ u.pending = [] ∧
      (∀ q, u.x 0 (.z q) = s.x 0 (.z q)) ∧ T < tf ∧ tf ≤ a p0 + hi ∧
      s.x 0 .b ≤ u.x 0 .b ∧ u.x 0 .b ≤ s.x 0 .b + (S.card : ℝ) / 10 ∧
      u.x 0 .b ≤ s.x 0 .b + ((S.filter (fun p => T < a p + 1 / 20)).card : ℝ) / 10

/-- The late allowance without a leading pulse: `log (5/2) / min (11/10) (b + 3/10) - 0.53`
(`≥ 0.30` at the cap, as `lamT`). -/
noncomputable def lamW (b : ℝ) : ℝ := 9162 / 10000 / min (11 / 10) (b + 3 / 10) - 530 / 1000

/-- **The sharp skewed step without a leading pulse is a theorem.** -/
theorem skewedFireStepBandW_at {b : ℝ} (hb : 7 / 100 ≤ b) : SkewedFireStepBandW (lamW b) b := by
  intro θ level rest hi T s S a p0 box config lvB thrB state recovery queue hp0 arr hT1 h0 h1
    below above H1 H2
  have Bpos : 0 < min (11 / 10 : ℝ) (b + 3 / 10) := lt_min (by norm_num) (by linarith)
  have card : (S.card : ℝ) / 10 ≤ 3 / 10 := by
    have : S.card ≤ 3 := by simpa using Finset.card_le_univ S
    have : (S.card : ℝ) ≤ 3 := by exact_mod_cast this
    linarith
  obtain ⟨u, tf, count, r, rested, date, pd, z, hlo, hhi, bl, bh, -, hr⟩ :=
    skewedFireStepCarriedW (Bm := min (11 / 10) (b + 3 / 10)) box config lvB thrB state recovery.1
      (min_le_min le_rfl (by linarith [recovery.2]))
      (by
        unfold lamW
        have e : 9162 / 10000 / min (11 / 10 : ℝ) (b + 3 / 10) * min (11 / 10) (b + 3 / 10) =
            9162 / 10000 := div_mul_cancel₀ _ Bpos.ne'
        have f : (9162 / 10000 / min (11 / 10 : ℝ) (b + 3 / 10) - 530 / 1000 + 529 / 1000) *
            min (11 / 10) (b + 3 / 10) = 9162 / 10000 / min (11 / 10 : ℝ) (b + 3 / 10) *
            min (11 / 10) (b + 3 / 10) - min (11 / 10) (b + 3 / 10) / 1000 := by ring
        rw [f, e]; linarith)
      queue hp0 arr T hT1 h0 h1 below above H1 H2
  exact ⟨u, tf, count, r, rested, date, pd, z, hlo, hhi, bl, bh.trans (min_le_right _ _), hr⟩

theorem lamW_cap {b : ℝ} (hb : 0 ≤ b) : 3 / 10 ≤ lamW b := by
  unfold lamW
  have h : 0 < min (11 / 10 : ℝ) (b + 3 / 10) := lt_min (by norm_num) (by linarith)
  rw [le_sub_iff_add_le, le_div_iff₀ h]; nlinarith [min_le_left (11 / 10 : ℝ) (b + 3 / 10)]

/-- The late allowance at a carried recovery `b` (as `OrderNecessity.NativeGold.lamOf`). -/
noncomputable def lamT (b : ℝ) : ℝ := 9162 / 10000 / min (11 / 10) (b + 1 / 5) - 530 / 1000

/-- **The sharp skewed step is a theorem** at every carried recovery, allowance `lamT b`. -/
theorem skewedFireStepBandT_at {b : ℝ} (hb : 7 / 100 ≤ b) : SkewedFireStepBandT (lamT b) b := by
  intro θ level rest hi T s S a p0 box config lvB thrB state recovery queue hp0 arr lead hT1 h0 h1
    below above H1 H2
  have Bpos : 0 < min (11 / 10 : ℝ) (b + 1 / 5) := lt_min (by norm_num) (by linarith)
  have card : ((S.card : ℝ) - 1) / 10 ≤ 1 / 5 := by
    have : S.card ≤ 3 := by simpa using Finset.card_le_univ S
    have : (S.card : ℝ) ≤ 3 := by exact_mod_cast this
    linarith
  obtain ⟨u, tf, count, r, rested, date, pd, z, hlo, hhi, bl, bh, -, hr⟩ :=
    skewedFireStepCarriedT (Bm := min (11 / 10) (b + 1 / 5)) box config lvB thrB state recovery.1
      (min_le_min le_rfl (by linarith [recovery.2]))
      (by
        unfold lamT
        have e : 9162 / 10000 / min (11 / 10 : ℝ) (b + 1 / 5) * min (11 / 10) (b + 1 / 5) =
            9162 / 10000 := div_mul_cancel₀ _ Bpos.ne'
        have f : (9162 / 10000 / min (11 / 10 : ℝ) (b + 1 / 5) - 530 / 1000 + 529 / 1000) *
            min (11 / 10) (b + 1 / 5) = 9162 / 10000 / min (11 / 10 : ℝ) (b + 1 / 5) *
            min (11 / 10) (b + 1 / 5) - min (11 / 10) (b + 1 / 5) / 1000 := by ring
        rw [f, e]; linarith)
      queue hp0 arr T lead hT1 h0 h1 below above H1 H2
  exact ⟨u, tf, count, r, rested, date, pd, z, hlo, hhi, bl,
    bh.trans ((min_le_right _ _).trans (by linarith)), hr⟩

theorem lamW_le_lamT {b : ℝ} (hb : 0 ≤ b) : lamW b ≤ lamT b := by
  unfold lamW lamT
  have h1 : 0 < min (11 / 10 : ℝ) (b + 1 / 5) := lt_min (by norm_num) (by linarith)
  have h2 : min (11 / 10 : ℝ) (b + 1 / 5) ≤ min (11 / 10) (b + 3 / 10) :=
    min_le_min le_rfl (by linarith)
  have := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 9162 / 10000 by norm_num) h1 h2
  linarith

theorem SkewedFireStepBandT.mono {Λ Λ' bHi bHi' : ℝ} (h : SkewedFireStepBandT Λ bHi)
    (hΛ : Λ' ≤ Λ) (hb : bHi' ≤ bHi) : SkewedFireStepBandT Λ' bHi' := by
  intro θ level rest hi T s S a p0 box config lvB thrB state recovery queue hp0 arr lead hT1 h0 h1
    below above H1 H2
  exact h box config lvB thrB state ⟨recovery.1, recovery.2.trans hb⟩ queue hp0 arr lead hT1 h0 h1
    below above H1 (fun p hp => (H2 p hp).trans (by linarith))

/-- **One cell of a lesson, from a carried state** (all three cases), with the recovery. -/
theorem cell_step_bandT {Λ Λw bHi : ℝ} (wide : SameDateStepWide) (skewed : SkewedFireStepBandT Λ bHi)
    (skewedW : SkewedFireStepBandW Λw bHi)
    (hbHi : bHi ≤ 11 / 10)
    {θ : Fin 1 → Parameters} {level rest W0 W1 : ℝ}
    {s : Snapshot 1} {S : Finset Port} {a : Port → ℝ} {z0 : Port → ℝ} {K : Port → ℕ}
    {fire : Counts → Finset Port → Bool} {k : Counts}
    (box : @PhysicalBox 1 θ (3 / 1000)) (config : BatchConfig θ level)
    (lvB : InRelativeBox (3 / 1000) 1 level)
    (thrB : ∀ p, InRelativeBox (3 / 1000) (2 / 25) ((θ 0).thresholds.error p) ∧
      InRelativeBox (3 / 1000) (1 / 200) ((θ 0).thresholds.auxReady p))
    (state : RestState θ s)
    (recovery : 7 / 100 ≤ s.x 0 .b ∧ s.x 0 .b ≤ bHi)
    (capCount : ∀ p, Real.log ((θ 0).cap p) ≤ z0 p + K p * dose θ p)
    (cert : Certified (gridOf θ z0 K) level fire)
    (corr : Corr (gridOf θ z0 K) s k) (bdd : ∀ p, k p ≤ K p)
    (queue : s.pending = arrivalQueue S a) (arr : ∀ q ∈ S, s.time ≤ a q ∧ a q + 24 ≤ rest)
    (hrest : s.time ≤ rest)
    (timing : TimingT Λ Λw nl level S a W0 W1 ((gridOf θ z0 K).score k S)
      (fun q => Real.exp ((gridOf θ z0 K).z q (k q))) (fire k S)) :
    ∃ u out count, Reach θ s u out count ∧ RestState θ u ∧ u.time = rest ∧ u.pending = [] ∧
      Corr (gridOf θ z0 K) u (((gridOf θ z0 K).sys fire).step k S) ∧
      (out = [] ↔ fire k S = false) ∧ (out = [] ∨ ∃ tf, out = [tf]) ∧
      (∀ tf ∈ out, W0 ≤ tf ∧ tf ≤ W1) ∧
      s.x 0 .b ≤ u.x 0 .b ∧ u.x 0 .b ≤ s.x 0 .b + (nl : ℝ) / 10 ∧
      ((∃ t, ∀ q ∈ S, a q = t) → u.x 0 .b = s.x 0 .b) := by
  have drive := batchDrive_of_corr corr S
  have card0 : (0 : ℝ) ≤ (nl : ℝ) / 10 := by positivity
  have emptyCase : S = ∅ → ∃ u out count, Reach θ s u out count ∧ RestState θ u ∧
      u.time = rest ∧ u.pending = [] ∧
      Corr (gridOf θ z0 K) u (((gridOf θ z0 K).sys fire).step k S) ∧
      (out = [] ↔ fire k S = false) ∧ (out = [] ∨ ∃ tf, out = [tf]) ∧
      (∀ tf ∈ out, W0 ≤ tf ∧ tf ≤ W1) ∧
      s.x 0 .b ≤ u.x 0 .b ∧ u.x 0 .b ≤ s.x 0 .b + (nl : ℝ) / 10 ∧
      ((∃ t, ∀ q ∈ S, a q = t) → u.x 0 .b = s.x 0 .b) := by
    intro hS
    subst hS
    have pend : s.pending = [] := by simp [queue, arrivalQueue]
    obtain ⟨u, count, r, rested, date, pd, z, b⟩ := empty_step_b config state pend hrest
    have hf : fire k ∅ = false := by
      cases h : fire k ∅
      · rfl
      · have := (cert k bdd ∅).1 h
        simp [Grid.score] at this
        linarith [config.fire.1]
    refine ⟨u, [], count, r, rested, date, pd, fun p => ?_, by simp [hf], Or.inl rfl,
      fun _ h => by simp at h, by rw [b], by rw [b]; linarith, fun _ => b⟩
    rw [LessonSys.step_silent (D := (gridOf θ z0 K).sys fire) hf, z p, corr p]
    simp [LessonSys.write]
  cases timing with
  | empty hS => exact emptyCase hS
  | same t lo hi ht lat =>
    by_cases hS : S = ∅
    · exact emptyCase hS
    obtain ⟨q0, hq0⟩ := Finset.nonempty_iff_ne_empty.2 hS
    have q2 : s.pending = arrivalQueue S (fun _ => t) := by
      rw [queue]; unfold arrivalQueue
      exact List.map_congr_left fun q hq => by rw [ht q (Finset.mem_toList.1 hq)]
    have hT := arr q0 hq0
    rw [ht q0 hq0] at hT
    obtain ⟨u, out, count, r, rested, date, pd, corr2, b2, hsil, hfire⟩ :=
      wide (lo := lo) (hi := hi) box config lvB thrB state ⟨recovery.1, recovery.2.trans hbHi⟩ capCount
        cert corr bdd q2 hT.1 hT.2 (fun hf => by
          obtain ⟨l0, l1, h0, h1, below, above, -⟩ := lat hf
          exact ⟨l0, l1, h0, h1, below, above⟩)
    refine ⟨u, out, count, r, rested, date, pd, corr2, ?_, ?_, ?_, by rw [b2], by rw [b2]; linarith,
      fun _ => b2⟩
    · cases hf : fire k S
      · simp [hsil hf]
      · obtain ⟨tf, rfl, -⟩ := hfire hf; simp
    · cases hf : fire k S
      · exact Or.inl (hsil hf)
      · obtain ⟨tf, rfl, -⟩ := hfire hf; exact Or.inr ⟨tf, rfl⟩
    · intro tf htf
      cases hf : fire k S
      · rw [hsil hf] at htf; simp at htf
      · obtain ⟨tf', rfl, a1, a2⟩ := hfire hf
        obtain ⟨-, -, -, -, -, -, w0, w1⟩ := lat hf
        simp at htf; subst htf
        exact ⟨by linarith, by linarith⟩
  | skew p0 hi T hf hp0 lead hT1 h0 h1 below above H1 H2 hnl w0 w1 =>
    have gz : ∀ (f : Port → ℝ), ∑ p ∈ S, Real.exp ((gridOf θ z0 K).z p (k p)) * f p =
        ∑ p ∈ S, Real.exp (s.x 0 (.z p)) * f p := fun f =>
      Finset.sum_congr rfl fun p _ => by rw [corr p]
    by_cases hsd : ∃ t, ∀ q ∈ S, a q = t
    · -- all deliveries on one date: M1's same-date step, recovery unchanged
      obtain ⟨t, ht⟩ := hsd
      have q2 : s.pending = arrivalQueue S (fun _ => t) := by
        rw [queue]; unfold arrivalQueue
        exact List.map_congr_left fun q hq => by rw [ht q (Finset.mem_toList.1 hq)]
      have hT := arr p0 hp0
      rw [ht p0 hp0] at hT
      obtain ⟨pl, hpl, hlead⟩ := lead
      rw [ht pl hpl] at hlead
      have lo1 : T - t ≤ 1 := by have := hT1 p0 hp0; rwa [ht p0 hp0] at this
      have below' : 1 / 10 + 1 / 10000 + (gridOf θ z0 K).score k S * response (T - t) < level := by
        have e : ∑ p ∈ S, Real.exp ((gridOf θ z0 K).z p (k p)) * R (T - a p) =
            (gridOf θ z0 K).score k S * response (T - t) := by
          unfold Grid.score; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun p hp => by rw [ht p hp, R_pulse (by linarith) lo1]
        rw [← e]; exact below
      have above' : level ≤ 1 / 10 + (gridOf θ z0 K).score k S * response hi := by
        have e : ∑ p ∈ S, Real.exp ((gridOf θ z0 K).z p (k p)) * R (a p0 + hi - a p) =
            (gridOf θ z0 K).score k S * response hi := by
          unfold Grid.score; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun p hp => by
            rw [ht p hp, ht p0 hp0, show t + hi - t = hi by ring, R_pulse h0 h1]
        rw [← e]; exact above
      obtain ⟨u, out, count, r, rested, date, pd, corr2, b2, -, hfire⟩ :=
        wide (lo := T - t) (hi := hi) box config lvB thrB state ⟨recovery.1, recovery.2.trans hbHi⟩
          capCount cert corr bdd q2 hT.1 hT.2
          (fun _ => ⟨by linarith, lo1, h0, h1, below', above'⟩)
      obtain ⟨tf, rfl, a1, a2⟩ := hfire hf
      refine ⟨u, [tf], count, r, rested, date, pd, corr2, by simp [hf], Or.inr ⟨tf, rfl⟩,
        fun t' ht' => ?_, by rw [b2], by rw [b2]; linarith, fun _ => b2⟩
      simp at ht'; subst ht'
      rw [ht p0 hp0] at w1
      exact ⟨by linarith, by linarith⟩
    obtain ⟨u, tf, count, r, rested, date, pd, z, hlo, hhi, bl, -, hr⟩ :=
      skewed box config lvB thrB state recovery queue hp0 arr lead hT1 h0 h1
        (by rw [← gz]; exact below) (by rw [← gz]; exact above) H1 H2
    refine ⟨u, [tf], count, r, rested, date, pd, fun p => ?_, by simp [hf], Or.inr ⟨tf, rfl⟩,
      fun t ht => ?_, bl, hr.trans (by gcongr), fun h => absurd h hsd⟩
    · rw [LessonSys.step_fire (D := (gridOf θ z0 K).sys fire) hf, z p, corr p]
    · simp at ht; subst ht
      exact ⟨by linarith, by linarith⟩

  | skewW p0 hi T hf hp0 hT1 h0 h1 below above H1 H2 hnl w0 w1 =>
    have gz : ∀ (f : Port → ℝ), ∑ p ∈ S, Real.exp ((gridOf θ z0 K).z p (k p)) * f p =
        ∑ p ∈ S, Real.exp (s.x 0 (.z p)) * f p := fun f =>
      Finset.sum_congr rfl fun p _ => by rw [corr p]
    by_cases hsd : ∃ t, ∀ q ∈ S, a q = t
    · -- all deliveries on one date: M1's same-date step, recovery unchanged
      obtain ⟨t, ht⟩ := hsd
      have q2 : s.pending = arrivalQueue S (fun _ => t) := by
        rw [queue]; unfold arrivalQueue
        exact List.map_congr_left fun q hq => by rw [ht q (Finset.mem_toList.1 hq)]
      have hT := arr p0 hp0
      rw [ht p0 hp0] at hT
      have lo1 : T - t ≤ 1 := by have := hT1 p0 hp0; rwa [ht p0 hp0] at this
      set lo := max 0 (T - t) with hlo
      have lo0 : 0 ≤ lo := le_max_left _ _
      have lo1' : lo ≤ 1 := max_le (by norm_num) lo1
      have below' : 1 / 10 + 1 / 10000 + (gridOf θ z0 K).score k S * response lo < level := by
        rcases le_total 0 (T - t) with hp | hn
        · have e : ∑ p ∈ S, Real.exp ((gridOf θ z0 K).z p (k p)) * R (T - a p) =
              (gridOf θ z0 K).score k S * response lo := by
            unfold Grid.score; rw [Finset.sum_mul, hlo, max_eq_right hp]
            exact Finset.sum_congr rfl fun p hp' => by rw [ht p hp', R_pulse hp lo1]
          rw [← e]; exact below
        · rw [hlo, max_eq_left hn]
          simp only [response, sub_self, mul_zero, Real.exp_zero]
          linarith [config.fire.1]
      have above' : level ≤ 1 / 10 + (gridOf θ z0 K).score k S * response hi := by
        have e : ∑ p ∈ S, Real.exp ((gridOf θ z0 K).z p (k p)) * R (a p0 + hi - a p) =
            (gridOf θ z0 K).score k S * response hi := by
          unfold Grid.score; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun p hp => by
            rw [ht p hp, ht p0 hp0, show t + hi - t = hi by ring, R_pulse h0 h1]
        rw [← e]; exact above
      obtain ⟨u, out, count, r, rested, date, pd, corr2, b2, -, hfire⟩ :=
        wide (lo := lo) (hi := hi) box config lvB thrB state ⟨recovery.1, recovery.2.trans hbHi⟩
          capCount cert corr bdd q2 hT.1 hT.2
          (fun _ => ⟨lo0, lo1', h0, h1, below', above'⟩)
      obtain ⟨tf, rfl, a1, a2⟩ := hfire hf
      refine ⟨u, [tf], count, r, rested, date, pd, corr2, by simp [hf], Or.inr ⟨tf, rfl⟩,
        fun t' ht' => ?_, by rw [b2], by rw [b2]; linarith, fun _ => b2⟩
      simp at ht'; subst ht'
      rw [ht p0 hp0] at w1
      exact ⟨by linarith [le_max_right 0 (T - t)], by linarith⟩
    obtain ⟨u, tf, count, r, rested, date, pd, z, hlo, hhi, bl, -, hr⟩ :=
      skewedW box config lvB thrB state recovery queue hp0 arr hT1 h0 h1
        (by rw [← gz]; exact below) (by rw [← gz]; exact above) H1 H2
    refine ⟨u, [tf], count, r, rested, date, pd, fun p => ?_, by simp [hf], Or.inr ⟨tf, rfl⟩,
      fun t ht => ?_, bl, hr.trans (by gcongr), fun h => absurd h hsd⟩
    · rw [LessonSys.step_fire (D := (gridOf θ z0 K).sys fire) hf, z p, corr p]
    · simp at ht; subst ht
      exact ⟨by linarith, by linarith⟩

end RecursiveLearning.Native.M4
