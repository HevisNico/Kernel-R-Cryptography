import M4.Latency
import Network.AcyclicNetwork

/-! # M4: one cell of a lesson, in the native semantics

A cell of a gadget lesson starts at rest at the lesson date `T`; its queue holds one delivery per
pulsed port, port `p` due at its arrival date `a p ≥ T` (`arrivalQueue`). Three cases:

* **no delivery** (`empty_step`, proved): the cell waits at rest; no FIRE, no gain moves;
* **one date for every delivery** (`sameDate_step`, proved): the cell waits at rest until the
  date, then M1 applies as a same-date batch (`native_lesson_step` for the silent branch,
  `batch_fire_exists` for the FIRE branch); the FIRE date is bounded by the latency window
  `fire_date_window`;
* **deliveries on several dates, FIRE branch** (`SkewedFireStep`, the named physical
  obligation of M4, stated here and proved in `M4/SkewFire.lean` as `Skew.skewedFireStep`):
  a leader port `p0` whose pulse alone reaches the level
  by `hi`, `lo ≥ 1/20`, every other pulse arriving no earlier than `6/5 - hi` before the leader (so no
  ERROR section starts before the FIRE) and the arrivals spread by at most `lo + 12/5` (so a
  late pulse ends its ERROR section during the protection that follows the FIRE). Then the cell
  fires exactly once, in `(a q + lo, a p0 + hi]`, writes no gain and is back at rest.

The canonical start of a lesson has recovery `b ∈ [7/100, 1/10]`, so the protection after a FIRE
lasts at least `0.96 + ln (5/2)/0.3 > 4` units even after two protected MARK sections, while an
ERROR section ends less than `1.6` units after its pulse arrives and starts at least `1.2` units
after it (nominal aux rates ±0.3 %, ERROR entry `2/25 ± 0.3 %`). These are the margins behind the
constants `6/5` and `12/5`. -/

namespace RecursiveLearning.Native.M4
open KernelR.Hybrid Set RecursiveLearning.Native RecursiveLearning.Native.Batch
  RecursiveLearning.Native.Lesson

/-- One delivery per port of `S`, port `p` due at `a p`. -/
noncomputable def arrivalQueue (S : Finset Port) (a : Port → ℝ) : List (Delivery 1) :=
  S.toList.map fun p => ⟨0, p, a p⟩

/-- **M4's physical obligation (one cell, FIRE branch, several dates).** See the module doc. -/
def SkewedFireStep : Prop :=
  ∀ {θ : Fin 1 → Parameters} {level rest lo hi : ℝ} {s : Snapshot 1} {S : Finset Port}
    {a : Port → ℝ} {p0 : Port},
    @PhysicalBox 1 θ (3 / 1000) → BatchConfig θ level → RestState θ s →
    (7 / 100 ≤ s.x 0 .b ∧ s.x 0 .b ≤ 1 / 10) →
    s.pending = arrivalQueue S a → p0 ∈ S → (∀ p ∈ S, s.time ≤ a p ∧ a p + 24 ≤ rest) →
    1 / 20 ≤ lo → lo ≤ 1 → 0 ≤ hi → hi ≤ 1 →
    1 / 10 + 1 / 10000 + batchDrive s S * response lo < level →
    level ≤ 1 / 10 + Real.exp (s.x 0 (.z p0)) * response hi →
    (∀ p ∈ S, a p0 + hi < a p + 6 / 5) →
    (∀ p ∈ S, ∀ q ∈ S, a p ≤ a q + lo + 12 / 5) →
    ∃ u tf count, Reach θ s u [tf] count ∧ RestState θ u ∧ u.time = rest ∧ u.pending = [] ∧
      (∀ q, u.x 0 (.z q) = s.x 0 (.z q)) ∧ (∃ q ∈ S, a q + lo < tf) ∧ tf ≤ a p0 + hi

theorem emissionTimes_single {θ : Fin 1 → Parameters} {s u : Snapshot 1}
    (e : ParameterExecution θ (fun _ _ => []) s u) : e.emissionTimes 0 = e.emissions.map Prod.snd := by
  unfold ParameterExecution.emissionTimes
  exact single_cell_times _

/-- A quiet run followed by a run with given emissions. -/
theorem reach_of_runs_emits {θ : Fin 1 → Parameters} {s v u : Snapshot 1} {l : List (Fin 1 × ℝ)}
    (h1 : Runs θ s v 0) (h2 : Emits θ v u l) : ∃ count, Reach θ s u (l.map Prod.snd) count := by
  obtain ⟨e, he⟩ := h1
  obtain ⟨f, hf⟩ := h2
  refine ⟨(e.append f).moveCount, e.append f, ?_, rfl⟩
  rw [emissionTimes_single, execution_emissions_append, List.length_eq_zero_iff.mp he, hf]
  rfl

theorem batchQueue_eq (S : Finset Port) (t : ℝ) :
    arrivalQueue S (fun _ => t) = batchQueue t S.toList [] := by
  simp [arrivalQueue, batchQueue]

/-- **No delivery.** -/
theorem empty_step {θ : Fin 1 → Parameters} {level rest : ℝ} {s : Snapshot 1}
    (config : BatchConfig θ level) (state : RestState θ s) (pend : s.pending = [])
    (ht : s.time ≤ rest) :
    ∃ u count, Reach θ s u [] count ∧ RestState θ u ∧ u.time = rest ∧ u.pending = [] ∧
      (∀ q, u.x 0 (.z q) = s.x 0 (.z q)) := by
  obtain ⟨u, run, rested, date, pd, z, -, -⟩ :=
    rest_wait (config.port 0) config.fire.1 state ht (by simp [pend])
  obtain ⟨count, r⟩ := reach_of_runs_emits run (Runs.emits (Runs.nil u))
  exact ⟨u, count, r, rested, date, pd.trans pend, z⟩

/-- **One date for every delivery** (M1 after a wait at rest). -/
theorem sameDate_step {θ : Fin 1 → Parameters} {level rest lo hi t : ℝ} {s : Snapshot 1}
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
    ∃ u out count, Reach θ s u out count ∧ RestState θ u ∧ u.time = rest ∧ u.pending = [] ∧
      Corr (gridOf θ z0 K) u (((gridOf θ z0 K).sys fire).step k S) ∧
      (fire k S = false → out = []) ∧
      (fire k S = true → ∃ tf, out = [tf] ∧ t + lo < tf ∧ tf ≤ t + hi) := by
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
  · obtain ⟨u, run2, rested2, date2, pend2, -, corr2⟩ :=
      native_lesson_step (rest := rest) box config rested recv capCount cert corrv bdd qv
        (by rw [date]; exact wait)
        (fun d hd => by simp at hd)
    rw [hf] at run2
    obtain ⟨count, r⟩ := reach_of_runs_emits run (Runs.emits run2)
    exact ⟨u, [], count, r, rested2, date2, pend2, corr2, fun _ => rfl, fun h => by simp at h⟩
  · obtain ⟨l0, l1, h0, h1, below, above⟩ := lat hf
    have fires : BatchFires v S.toList.toFinset level := by
      rw [Finset.toList_toFinset]
      apply batchFires_of_le rested
      rw [drive]; exact (cert k bdd S).1 hf
    obtain ⟨u, tf, emits, t1, t2, contact, rested2, date2, pend2, z2, -⟩ :=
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
    refine ⟨u, [tf], count, r, rested2, date2, pend2, ?_, fun h => by simp at h,
      fun _ => ⟨tf, rfl, win⟩⟩
    intro p
    rw [LessonSys.step_fire (D := (gridOf θ z0 K).sys fire) hf, z2 p, corrv p]

end RecursiveLearning.Native.M4

namespace RecursiveLearning.Native.M4
open KernelR.Hybrid Set RecursiveLearning.Native RecursiveLearning.Native.Batch
  RecursiveLearning.Native.Lesson

/-- How a cell's batch is timed (data for `cell_step`). -/
inductive Timing (level : ℝ) (S : Finset Port) (a : Port → ℝ) (W0 W1 : ℝ)
    (score : ℝ) (gain : Port → ℝ) (fires : Bool) : Prop
  /-- no delivery -/
  | empty : S = ∅ → Timing level S a W0 W1 score gain fires
  /-- one date `t` for every delivery; latency window `(lo, hi]` when the batch fires -/
  | same (t lo hi : ℝ) : (∀ q ∈ S, a q = t) →
      (fires = true → 0 ≤ lo ∧ lo ≤ 1 ∧ 0 ≤ hi ∧ hi ≤ 1 ∧
        1 / 10 + 1 / 10000 + score * response lo < level ∧
        level ≤ 1 / 10 + score * response hi ∧
        W0 ≤ t + lo ∧ t + hi ≤ W1) →
      Timing level S a W0 W1 score gain fires
  /-- several dates, FIRE branch, leader `p0` -/
  | skew (p0 : Port) (lo hi : ℝ) : fires = true → p0 ∈ S → 1 / 20 ≤ lo → lo ≤ 1 → 0 ≤ hi →
      hi ≤ 1 →
      1 / 10 + 1 / 10000 + score * response lo < level →
      level ≤ 1 / 10 + gain p0 * response hi →
      (∀ p ∈ S, a p0 + hi < a p + 6 / 5) → (∀ p ∈ S, ∀ q ∈ S, a p ≤ a q + lo + 12 / 5) →
      (∀ q ∈ S, W0 ≤ a q + lo) → a p0 + hi ≤ W1 →
      Timing level S a W0 W1 score gain fires

/-- **One cell of a lesson**, in all three cases. -/
theorem cell_step (skewed : SkewedFireStep) {θ : Fin 1 → Parameters} {level rest W0 W1 : ℝ}
    {s : Snapshot 1} {S : Finset Port} {a : Port → ℝ} {z0 : Port → ℝ} {K : Port → ℕ}
    {fire : Counts → Finset Port → Bool} {k : Counts}
    (box : @PhysicalBox 1 θ (3 / 1000)) (config : BatchConfig θ level) (state : RestState θ s)
    (recovery : 7 / 100 ≤ s.x 0 .b ∧ s.x 0 .b ≤ 1 / 10)
    (capCount : ∀ p, Real.log ((θ 0).cap p) ≤ z0 p + K p * dose θ p)
    (cert : Certified (gridOf θ z0 K) level fire)
    (corr : Corr (gridOf θ z0 K) s k) (bdd : ∀ p, k p ≤ K p)
    (queue : s.pending = arrivalQueue S a) (arr : ∀ q ∈ S, s.time ≤ a q ∧ a q + 24 ≤ rest)
    (hrest : s.time ≤ rest)
    (timing : Timing level S a W0 W1 ((gridOf θ z0 K).score k S)
      (fun q => Real.exp ((gridOf θ z0 K).z q (k q))) (fire k S)) :
    ∃ u out count, Reach θ s u out count ∧ RestState θ u ∧ u.time = rest ∧ u.pending = [] ∧
      Corr (gridOf θ z0 K) u (((gridOf θ z0 K).sys fire).step k S) ∧
      (out = [] ↔ fire k S = false) ∧ (out = [] ∨ ∃ tf, out = [tf]) ∧
      ∀ tf ∈ out, W0 ≤ tf ∧ tf ≤ W1 := by
  have drive := batchDrive_of_corr corr S
  have emptyCase : S = ∅ → ∃ u out count, Reach θ s u out count ∧ RestState θ u ∧
      u.time = rest ∧ u.pending = [] ∧
      Corr (gridOf θ z0 K) u (((gridOf θ z0 K).sys fire).step k S) ∧
      (out = [] ↔ fire k S = false) ∧ (out = [] ∨ ∃ tf, out = [tf]) ∧
      ∀ tf ∈ out, W0 ≤ tf ∧ tf ≤ W1 := by
    intro hS
    subst hS
    have pend : s.pending = [] := by simp [queue, arrivalQueue]
    obtain ⟨u, count, r, rested, date, pd, z⟩ := empty_step config state pend hrest
    have hf : fire k ∅ = false := by
      cases h : fire k ∅
      · rfl
      · have := (cert k bdd ∅).1 h
        simp [Grid.score] at this
        linarith [config.fire.1]
    refine ⟨u, [], count, r, rested, date, pd, fun p => ?_, by simp [hf], Or.inl rfl,
      fun _ h => by simp at h⟩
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
    obtain ⟨u, out, count, r, rested, date, pd, corr2, hsil, hfire⟩ :=
      sameDate_step (lo := lo) (hi := hi) box config state recovery capCount cert corr bdd q2
        hT.1 hT.2 (fun hf => by
          obtain ⟨l0, l1, h0, h1, below, above, -⟩ := lat hf
          exact ⟨l0, l1, h0, h1, below, above⟩)
    refine ⟨u, out, count, r, rested, date, pd, corr2, ?_, ?_, ?_⟩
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
    obtain ⟨u, tf, count, r, rested, date, pd, z, ⟨q, hq, hlo⟩, hhi⟩ :=
      skewed box config state recovery queue hp0 arr l0 l1 h0 h1
        (by rw [drive]; exact below)
        (by rw [corr p0]; exact above) H1 H2
    refine ⟨u, [tf], count, r, rested, date, pd, fun p => ?_, by simp [hf], Or.inr ⟨tf, rfl⟩,
      fun t ht => ?_⟩
    · rw [LessonSys.step_fire (D := (gridOf θ z0 K).sys fire) hf, z p, corr p]
    · simp at ht; subst ht
      exact ⟨by linarith [w0 q hq], by linarith⟩

end RecursiveLearning.Native.M4

namespace RecursiveLearning.Native.M4
open KernelR.Hybrid Set RecursiveLearning.Native RecursiveLearning.Native.Batch
  RecursiveLearning.Native.Lesson

/-- **Consistency of the named obligation with M1.** `SkewedFireStep` restricted to batches whose
pulses all arrive on one date is a theorem: it is M1's FIRE branch (`batch_fire_exists`) with the
latency window `fire_date_window`. -/
theorem skewedFireStep_sameDate {θ : Fin 1 → Parameters} {level rest lo hi t : ℝ} {s : Snapshot 1}
    {S : Finset Port} {p0 : Port}
    (box : @PhysicalBox 1 θ (3 / 1000)) (config : BatchConfig θ level) (state : RestState θ s)
    (recovery : 7 / 100 ≤ s.x 0 .b ∧ s.x 0 .b ≤ 1 / 10)
    (queue : s.pending = arrivalQueue S (fun _ => t)) (hp0 : p0 ∈ S) (ht : s.time ≤ t)
    (wait : t + 24 ≤ rest) (l0 : 0 ≤ lo) (l1 : lo ≤ 1) (h0 : 0 ≤ hi) (h1 : hi ≤ 1)
    (below : 1 / 10 + 1 / 10000 + batchDrive s S * response lo < level)
    (above : level ≤ 1 / 10 + Real.exp (s.x 0 (.z p0)) * response hi) :
    ∃ u tf count, Reach θ s u [tf] count ∧ RestState θ u ∧ u.time = rest ∧ u.pending = [] ∧
      (∀ q, u.x 0 (.z q) = s.x 0 (.z q)) ∧ (∃ q ∈ S, t + lo < tf) ∧ tf ≤ t + hi := by
  obtain ⟨v, run, rested, date, pd, z, b, -⟩ :=
    rest_wait (config.port 0) config.fire.1 state ht (by
      intro d hd
      rw [queue] at hd
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hd
      exact le_rfl)
  have recv : 7 / 100 ≤ v.x 0 .b ∧ v.x 0 .b ≤ 1 / 10 := by rw [b]; exact recovery
  have qv : v.pending = batchQueue v.time S.toList [] := by
    rw [pd, queue, date, batchQueue_eq]
  have dv : batchDrive v S = batchDrive s S := by
    unfold batchDrive; exact Finset.sum_congr rfl fun q _ => by rw [z q]
  have lead : Real.exp (s.x 0 (.z p0)) ≤ batchDrive s S :=
    Finset.single_le_sum (f := fun q => Real.exp (s.x 0 (.z q))) (fun q _ => (Real.exp_pos _).le) hp0
  have r0 := response_nonnegative h0
  have rmono : response hi ≤ response 1 :=
    response_strictMono_pulse.monotoneOn ⟨h0, h1⟩ ⟨zero_le_one, le_rfl⟩ h1
  have above' : level ≤ 1 / 10 + batchDrive s S * response hi := by
    have := mul_le_mul_of_nonneg_right lead r0; linarith
  have fires : BatchFires v S.toList.toFinset level := by
    rw [Finset.toList_toFinset]
    apply batchFires_of_le rested
    rw [dv]
    have := mul_le_mul_of_nonneg_left rmono (batchDrive_nonneg s S); linarith
  obtain ⟨u, tf, emits, t1, t2, contact, rested2, date2, pend2, z2, -⟩ :=
    batch_fire_exists (rest := rest) box config rested recv (Finset.nodup_toList S) qv
      (by rw [date]; linarith) (fun d hd => by simp at hd)
      (early_quiet _ box rested config.fire.1) fires
  rw [Finset.toList_toFinset, dv, date] at contact
  rw [date] at t1 t2
  have G : 1 / 10 ≤ batchDrive s S := by
    have r1 := response_uniform_upper h0
    have f1 := config.fire.1
    by_contra hG; push Not at hG
    nlinarith [batchDrive_nonneg s S]
  have win := fire_date_window rested.charge G ⟨by linarith, t2⟩ contact l0 l1 h0 h1 below above'
  obtain ⟨count, r⟩ := reach_of_runs_emits run emits
  exact ⟨u, tf, count, r, rested2, date2, pend2, fun q => (z2 q).trans (z q), ⟨p0, hp0, win.1⟩,
    win.2⟩

end RecursiveLearning.Native.M4
