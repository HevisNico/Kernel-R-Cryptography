import M4.Cell

/-! # M5: one cell of a lesson, started from a carried state with a drifted recovery `b`

M4's `cell_step` starts every cell at recovery `b ∈ [7/100, 1/10]`. On the real device `b` is
carried from one lesson to the next and only moves up: a MARK section that runs while the main
unit is protected (a pulse arriving within `0.04` before the FIRE or during the refractory period)
adds `(m_mark - m_silent)/2 = 1/10` (exactly, for a whole section; less for a partial one), until
the cap `11/10`. This file tracks `b` through one cell of one lesson.

* `empty_step_b`, `sameDate_step_b` (**proved**, M1 regime `b ≤ 1/10`): no delivery, or one
  date for every delivery, leaves `b` unchanged.
* `SameDateStepWide`: the same statement for `b ∈ [7/100, 11/10]` (**proved** in
  `M5/Wide.lean`, `sameDateStepWide`). Its
  silent branch is already `b`-independent in M1 (`NativeBatchClip.settle_*` take
  `b ∈ [0, 11/10]`); only the FIRE branch (`fire_rest_exists`) uses `b ≤ 1/10`, through
  `slow_duration_bound` (SLOW lasts `≥ 6`). At `b ≤ 11/10` SLOW still lasts `≥ ln(5/2)/(11/10)`
  `≥ 0.83`, so the protection after a FIRE lasts `≥ 1.83`, while the batch's own ERROR sections
  end less than `1.53` after the date (`M5/py/consts.py`): the margin is `≥ 0.35`.
* `SkewedFireStepBand Λ bHi` (**named obligation**, the carried form of M4's `SkewedFireStep`):
  start recovery in `[7/100, bHi]`, late pulses at most `Λ` after `a q + lo`; the cell fires once,
  writes no gain, and its recovery rises by at most `1/10` per delivery. **Proved** in
  `M5/Wide.lean` for `Λ = 3/10`, `bHi = 11/10` (`skewedFireStepBand_cap`).
* `TimingL Λ`: M4's `Timing` with late allowance `Λ` (M4: `Λ = 12/5`).
* `cell_step_band`: the three cases, from a carried rest state with `b ∈ [7/100, bHi]`
  (`bHi ≤ 11/10`), ending at rest with `b ≤ b' ≤ b + |S|/10`, and `b' = b` unless the batch is
  skewed. -/

namespace RecursiveLearning.Native.M4
open KernelR.Hybrid Set RecursiveLearning.Native RecursiveLearning.Native.Batch
  RecursiveLearning.Native.Lesson

/-- **No delivery**, with the recovery. -/
theorem empty_step_b {θ : Fin 1 → Parameters} {level rest : ℝ} {s : Snapshot 1}
    (config : BatchConfig θ level) (state : RestState θ s) (pend : s.pending = [])
    (ht : s.time ≤ rest) :
    ∃ u count, Reach θ s u [] count ∧ RestState θ u ∧ u.time = rest ∧ u.pending = [] ∧
      (∀ q, u.x 0 (.z q) = s.x 0 (.z q)) ∧ u.x 0 .b = s.x 0 .b := by
  obtain ⟨u, run, rested, date, pd, z, b, -⟩ :=
    rest_wait (config.port 0) config.fire.1 state ht (by simp [pend])
  obtain ⟨count, r⟩ := reach_of_runs_emits run (Runs.emits (Runs.nil u))
  exact ⟨u, count, r, rested, date, pd.trans pend, z, b⟩

/-- The conclusion of a same-date step, with the recovery unchanged. -/
def SameDateOut (θ : Fin 1 → Parameters) (s : Snapshot 1) (rest lo hi t : ℝ) (c : Grid)
    (fire : Counts → Finset Port → Bool) (k : Counts) (S : Finset Port) : Prop :=
  ∃ u out count, Reach θ s u out count ∧ RestState θ u ∧ u.time = rest ∧ u.pending = [] ∧
    Corr c u ((c.sys fire).step k S) ∧ u.x 0 .b = s.x 0 .b ∧
    (fire k S = false → out = []) ∧
    (fire k S = true → ∃ tf, out = [tf] ∧ t + lo < tf ∧ tf ≤ t + hi)

/-- **One date for every delivery**, with the recovery (M1 regime). -/
theorem sameDate_step_b {θ : Fin 1 → Parameters} {level rest lo hi t : ℝ} {s : Snapshot 1}
    {S : Finset Port} {z0 : Port → ℝ} {K : Port → ℕ} {fire : Counts → Finset Port → Bool}
    {k : Counts}
    (box : @PhysicalBox 1 θ (3 / 1000)) (config : BatchConfig θ level) (state : RestState θ s)
    (recovery : 7 / 100 ≤ s.x 0 .b ∧ s.x 0 .b ≤ 1 / 10)
    (capCount : ∀ p, Real.log ((θ 0).cap p) ≤ z0 p + K p * dose θ p)
    (cert : Certified (gridOf θ z0 K) level fire)
    (corr : Corr (gridOf θ z0 K) s k) (bdd : ∀ p, k p ≤ K p)
    (queue : s.pending = arrivalQueue S (fun _ => t)) (ht : s.time ≤ t) (wait : t + 24 ≤ rest)
    (lat : fire k S = true → 0 ≤ lo ∧ lo ≤ 1 ∧ 0 ≤ hi ∧ hi ≤ 1 ∧
      1 / 10 + 1 / 10000 + (gridOf θ z0 K).score k S * response lo < level ∧
      level ≤ 1 / 10 + (gridOf θ z0 K).score k S * response hi) :
    SameDateOut θ s rest lo hi t (gridOf θ z0 K) fire k S := by
  obtain ⟨v, run, rested, date, pd, z, b, -⟩ :=
    rest_wait (config.port 0) config.fire.1 state ht (by
      intro d hd
      rw [queue] at hd
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hd
      exact le_rfl)
  have corrv : Corr (gridOf θ z0 K) v k := fun p => (z p).trans (corr p)
  have recv : 7 / 100 ≤ v.x 0 .b ∧ v.x 0 .b ≤ 1 / 10 := by rw [b]; exact recovery
  have qv : v.pending = batchQueue v.time S.toList [] := by
    rw [pd, queue, date, batchQueue_eq]
  have drive := batchDrive_of_corr corrv S
  cases hf : fire k S
  · obtain ⟨u, run2, rested2, date2, pend2, b2, corr2⟩ :=
      native_lesson_step (rest := rest) box config rested recv capCount cert corrv bdd qv
        (by rw [date]; exact wait)
        (fun d hd => by simp at hd)
    rw [hf] at run2
    obtain ⟨count, r⟩ := reach_of_runs_emits run (Runs.emits run2)
    exact ⟨u, [], count, r, rested2, date2, pend2, corr2, b2.trans b, fun _ => rfl,
      fun h => by rw [hf] at h; cases h⟩
  · obtain ⟨l0, l1, h0, h1, below, above⟩ := lat hf
    have fires : BatchFires v S.toList.toFinset level := by
      rw [Finset.toList_toFinset]
      apply batchFires_of_le rested
      rw [drive]; exact (cert k bdd S).1 hf
    obtain ⟨u, tf, emits, t1, t2, contact, rested2, date2, pend2, z2, b2⟩ :=
      batch_fire_exists (rest := rest) box config rested recv (Finset.nodup_toList S) qv
        (by rw [date]; linarith) (fun d hd => by simp at hd)
        (early_quiet _ box rested config.fire.1) fires
    rw [Finset.toList_toFinset] at contact
    rw [drive, date] at contact
    rw [date] at t1 t2
    have G : 1 / 10 ≤ (gridOf θ z0 K).score k S := by
      have r1 := response_uniform_upper h0
      have f1 := config.fire.1
      by_contra hG; push Not at hG
      have hr0 : 0 ≤ response hi := response_nonnegative h0
      nlinarith
    have win := fire_date_window rested.charge G ⟨by linarith, t2⟩ contact l0 l1 h0 h1 below
      above
    obtain ⟨count, r⟩ := reach_of_runs_emits run emits
    refine ⟨u, [tf], count, r, rested2, date2, pend2, ?_, b2.trans b, (fun h => by rw [hf] at h; cases h),
      fun _ => ⟨tf, rfl, win⟩⟩
    intro p
    rw [LessonSys.step_fire (D := (gridOf θ z0 K).sys fire) hf, z2 p, corrv p]

/-- **Named obligation: M1's same-date step at a drifted recovery** `b ∈ [7/100, 11/10]`
(proved for `b ≤ 1/10` by `sameDate_step_b`; see the module doc for the margin). -/
def SameDateStepWide : Prop :=
  ∀ {θ : Fin 1 → Parameters} {level rest lo hi t : ℝ} {s : Snapshot 1}
    {S : Finset Port} {z0 : Port → ℝ} {K : Port → ℕ} {fire : Counts → Finset Port → Bool}
    {k : Counts},
    @PhysicalBox 1 θ (3 / 1000) → BatchConfig θ level → InRelativeBox (3 / 1000) 1 level →
    (∀ p, InRelativeBox (3 / 1000) (2 / 25) ((θ 0).thresholds.error p) ∧
      InRelativeBox (3 / 1000) (1 / 200) ((θ 0).thresholds.auxReady p)) →
    RestState θ s →
    (7 / 100 ≤ s.x 0 .b ∧ s.x 0 .b ≤ 11 / 10) →
    (∀ p, Real.log ((θ 0).cap p) ≤ z0 p + K p * dose θ p) →
    Certified (gridOf θ z0 K) level fire →
    Corr (gridOf θ z0 K) s k → (∀ p, k p ≤ K p) →
    s.pending = arrivalQueue S (fun _ => t) → s.time ≤ t → t + 24 ≤ rest →
    (fire k S = true → 0 ≤ lo ∧ lo ≤ 1 ∧ 0 ≤ hi ∧ hi ≤ 1 ∧
      1 / 10 + 1 / 10000 + (gridOf θ z0 K).score k S * response lo < level ∧
      level ≤ 1 / 10 + (gridOf θ z0 K).score k S * response hi) →
    SameDateOut θ s rest lo hi t (gridOf θ z0 K) fire k S

/-- **Named obligation: the skewed FIRE step at a carried recovery.** As `SkewedFireStep`, with
the start recovery in `[7/100, bHi]`, late allowance `Λ` in (H2), and the recovery accounted:
it never decreases and rises by at most `1/10` per delivery. -/
def SkewedFireStepBand (Λ bHi : ℝ) : Prop :=
  ∀ {θ : Fin 1 → Parameters} {level rest lo hi : ℝ} {s : Snapshot 1} {S : Finset Port}
    {a : Port → ℝ} {p0 : Port},
    @PhysicalBox 1 θ (3 / 1000) → BatchConfig θ level → InRelativeBox (3 / 1000) 1 level →
    (∀ p, InRelativeBox (3 / 1000) (2 / 25) ((θ 0).thresholds.error p) ∧
      InRelativeBox (3 / 1000) (1 / 200) ((θ 0).thresholds.auxReady p)) →
    RestState θ s →
    (7 / 100 ≤ s.x 0 .b ∧ s.x 0 .b ≤ bHi) →
    s.pending = arrivalQueue S a → p0 ∈ S → (∀ p ∈ S, s.time ≤ a p ∧ a p + 24 ≤ rest) →
    1 / 20 ≤ lo → lo ≤ 1 → 0 ≤ hi → hi ≤ 1 →
    1 / 10 + 1 / 10000 + batchDrive s S * response lo < level →
    level ≤ 1 / 10 + Real.exp (s.x 0 (.z p0)) * response hi →
    (∀ p ∈ S, a p0 + hi < a p + 6 / 5) →
    (∀ p ∈ S, ∀ q ∈ S, a p ≤ a q + lo + Λ) →
    ∃ u tf count, Reach θ s u [tf] count ∧ RestState θ u ∧ u.time = rest ∧ u.pending = [] ∧
      (∀ q, u.x 0 (.z q) = s.x 0 (.z q)) ∧ (∃ q ∈ S, a q + lo < tf) ∧ tf ≤ a p0 + hi ∧
      s.x 0 .b ≤ u.x 0 .b ∧ u.x 0 .b ≤ s.x 0 .b + (S.card : ℝ) / 10

/-- The band obligation is monotone: a smaller late allowance or a smaller start band is
weaker. -/
theorem SkewedFireStepBand.mono {Λ Λ' bHi bHi' : ℝ} (h : SkewedFireStepBand Λ bHi)
    (hΛ : Λ' ≤ Λ) (hb : bHi' ≤ bHi) : SkewedFireStepBand Λ' bHi' := by
  intro θ level rest lo hi s S a p0 box config lvB thrB state recovery queue hp0 arr l0 l1 h0 h1
    below above H1 H2
  exact h box config lvB thrB state ⟨recovery.1, recovery.2.trans hb⟩ queue hp0 arr l0 l1 h0 h1
    below above H1 (fun p hp q hq => (H2 p hp q hq).trans (by linarith))

/-- How a cell's batch is timed, with late allowance `Λ` (M4's `Timing` is `Λ = 12/5`). -/
inductive TimingL (Λ level : ℝ) (S : Finset Port) (a : Port → ℝ) (W0 W1 : ℝ)
    (score : ℝ) (gain : Port → ℝ) (fires : Bool) : Prop
  | empty : S = ∅ → TimingL Λ level S a W0 W1 score gain fires
  | same (t lo hi : ℝ) : (∀ q ∈ S, a q = t) →
      (fires = true → 0 ≤ lo ∧ lo ≤ 1 ∧ 0 ≤ hi ∧ hi ≤ 1 ∧
        1 / 10 + 1 / 10000 + score * response lo < level ∧
        level ≤ 1 / 10 + score * response hi ∧
        W0 ≤ t + lo ∧ t + hi ≤ W1) →
      TimingL Λ level S a W0 W1 score gain fires
  | skew (p0 : Port) (lo hi : ℝ) : fires = true → p0 ∈ S → 1 / 20 ≤ lo → lo ≤ 1 → 0 ≤ hi → hi ≤ 1 →
      1 / 10 + 1 / 10000 + score * response lo < level →
      level ≤ 1 / 10 + gain p0 * response hi →
      (∀ p ∈ S, a p0 + hi < a p + 6 / 5) → (∀ p ∈ S, ∀ q ∈ S, a p ≤ a q + lo + Λ) →
      (∀ q ∈ S, W0 ≤ a q + lo) → a p0 + hi ≤ W1 →
      TimingL Λ level S a W0 W1 score gain fires

/-- M4's timing data are `TimingL (12/5)`. -/
theorem TimingL.of_timing {level W0 W1 score : ℝ} {S : Finset Port} {a gain : Port → ℝ}
    {fires : Bool} (h : Timing level S a W0 W1 score gain fires) :
    TimingL (12 / 5) level S a W0 W1 score gain fires := by
  cases h with
  | empty hS => exact .empty hS
  | same t lo hi ht lat => exact .same t lo hi ht lat
  | skew p0 lo hi hf hp0 l0 l1 h0 h1 below above H1 H2 w0 w1 =>
    exact .skew p0 lo hi hf hp0 l0 l1 h0 h1 below above H1 H2 w0 w1

/-- **One cell of a lesson, from a carried state** (all three cases), with the recovery. -/
theorem cell_step_band {Λ bHi : ℝ} (wide : SameDateStepWide) (skewed : SkewedFireStepBand Λ bHi)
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
    (timing : TimingL Λ level S a W0 W1 ((gridOf θ z0 K).score k S)
      (fun q => Real.exp ((gridOf θ z0 K).z q (k q))) (fire k S)) :
    ∃ u out count, Reach θ s u out count ∧ RestState θ u ∧ u.time = rest ∧ u.pending = [] ∧
      Corr (gridOf θ z0 K) u (((gridOf θ z0 K).sys fire).step k S) ∧
      (out = [] ↔ fire k S = false) ∧ (out = [] ∨ ∃ tf, out = [tf]) ∧
      (∀ tf ∈ out, W0 ≤ tf ∧ tf ≤ W1) ∧
      s.x 0 .b ≤ u.x 0 .b ∧ u.x 0 .b ≤ s.x 0 .b + (S.card : ℝ) / 10 ∧
      ((∃ t, ∀ q ∈ S, a q = t) → u.x 0 .b = s.x 0 .b) := by
  have drive := batchDrive_of_corr corr S
  have card0 : (0 : ℝ) ≤ (S.card : ℝ) / 10 := by positivity
  have emptyCase : S = ∅ → ∃ u out count, Reach θ s u out count ∧ RestState θ u ∧
      u.time = rest ∧ u.pending = [] ∧
      Corr (gridOf θ z0 K) u (((gridOf θ z0 K).sys fire).step k S) ∧
      (out = [] ↔ fire k S = false) ∧ (out = [] ∨ ∃ tf, out = [tf]) ∧
      (∀ tf ∈ out, W0 ≤ tf ∧ tf ≤ W1) ∧
      s.x 0 .b ≤ u.x 0 .b ∧ u.x 0 .b ≤ s.x 0 .b + (S.card : ℝ) / 10 ∧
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
      fun _ h => by simp at h, by rw [b], by rw [b]; simp, fun _ => b⟩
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
  | skew p0 lo hi hf hp0 l0 l1 h0 h1 below above H1 H2 w0 w1 =>
    by_cases hsd : ∃ t, ∀ q ∈ S, a q = t
    · -- all deliveries on one date: M1's same-date step, recovery unchanged
      obtain ⟨t, ht⟩ := hsd
      have q2 : s.pending = arrivalQueue S (fun _ => t) := by
        rw [queue]; unfold arrivalQueue
        exact List.map_congr_left fun q hq => by rw [ht q (Finset.mem_toList.1 hq)]
      have hT := arr p0 hp0
      rw [ht p0 hp0] at hT
      have lead : Real.exp ((gridOf θ z0 K).z p0 (k p0)) ≤ (gridOf θ z0 K).score k S :=
        Finset.single_le_sum (f := fun q => Real.exp ((gridOf θ z0 K).z q (k q)))
          (fun q _ => (Real.exp_pos _).le) hp0
      have r0 := response_nonnegative h0
      have above' : level ≤ 1 / 10 + (gridOf θ z0 K).score k S * response hi := by
        have := mul_le_mul_of_nonneg_right lead r0; linarith
      obtain ⟨u, out, count, r, rested, date, pd, corr2, b2, -, hfire⟩ :=
        wide (lo := lo) (hi := hi) box config lvB thrB state ⟨recovery.1, recovery.2.trans hbHi⟩ capCount
          cert corr bdd q2 hT.1 hT.2 (fun _ => ⟨by linarith, l1, h0, h1, below, above'⟩)
      obtain ⟨tf, rfl, a1, a2⟩ := hfire hf
      refine ⟨u, [tf], count, r, rested, date, pd, corr2, by simp [hf], Or.inr ⟨tf, rfl⟩,
        fun t' ht' => ?_, by rw [b2], by rw [b2]; linarith, fun _ => b2⟩
      simp at ht'; subst ht'
      have e0 := w0 p0 hp0
      rw [ht p0 hp0] at e0 w1
      exact ⟨by linarith, by linarith⟩
    obtain ⟨u, tf, count, r, rested, date, pd, z, ⟨q, hq, hlo⟩, hhi, bl, bh⟩ :=
      skewed box config lvB thrB state recovery queue hp0 arr l0 l1 h0 h1
        (by rw [drive]; exact below)
        (by rw [corr p0]; exact above) H1 H2
    refine ⟨u, [tf], count, r, rested, date, pd, fun p => ?_, by simp [hf], Or.inr ⟨tf, rfl⟩,
      fun t ht => ?_, bl, bh, fun h => absurd h hsd⟩
    · rw [LessonSys.step_fire (D := (gridOf θ z0 K).sys fire) hf, z p, corr p]
    · simp at ht; subst ht
      exact ⟨by linarith [w0 q hq], by linarith⟩

/-- **The M1 part of the wide obligation is a theorem**: at `b ≤ 1/10`. -/
theorem sameDateStepWide_M1 {θ : Fin 1 → Parameters} {level rest lo hi t : ℝ} {s : Snapshot 1}
    {S : Finset Port} {z0 : Port → ℝ} {K : Port → ℕ} {fire : Counts → Finset Port → Bool}
    {k : Counts}
    (box : @PhysicalBox 1 θ (3 / 1000)) (config : BatchConfig θ level) (state : RestState θ s)
    (recovery : 7 / 100 ≤ s.x 0 .b ∧ s.x 0 .b ≤ 1 / 10)
    (capCount : ∀ p, Real.log ((θ 0).cap p) ≤ z0 p + K p * dose θ p)
    (cert : Certified (gridOf θ z0 K) level fire)
    (corr : Corr (gridOf θ z0 K) s k) (bdd : ∀ p, k p ≤ K p)
    (queue : s.pending = arrivalQueue S (fun _ => t)) (ht : s.time ≤ t) (wait : t + 24 ≤ rest)
    (lat : fire k S = true → 0 ≤ lo ∧ lo ≤ 1 ∧ 0 ≤ hi ∧ hi ≤ 1 ∧
      1 / 10 + 1 / 10000 + (gridOf θ z0 K).score k S * response lo < level ∧
      level ≤ 1 / 10 + (gridOf θ z0 K).score k S * response hi) :
    SameDateOut θ s rest lo hi t (gridOf θ z0 K) fire k S :=
  sameDate_step_b box config state recovery capCount cert corr bdd queue ht wait lat

end RecursiveLearning.Native.M4
