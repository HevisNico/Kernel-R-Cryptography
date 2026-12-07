import M4.SkewCarried
import M5.CellBand

/-! # M5: the two single-cell obligations of the carried device, proved

* `skewedFireStepBand_cap : SkewedFireStepBand (3/10) (11/10)`: the skewed FIRE step from a
  carried rest state at any recovery `b ∈ [7/100, 11/10]`, late allowance `3/10` (the allowance
  at the cap: a late pulse's sensor is READY again `≤ 1.526` after its arrival, while the
  protection lasts `≥ 0.997 + log (5/2) / (11/10) ≥ 1.830`). From `Skew.skewedFireStepCarried`.
* `sameDateStepWide : SameDateStepWide`: M1's same-date step at any carried recovery. Its silent
  branch does not involve the recovery (M1's settle-and-write, `batch_silent_any`); its FIRE
  branch is the skewed step with one date (no MARK section is protected: the FIRE comes
  `> 11/200` after the date, every MARK section ends `< 1/20` after it; so `b' = b`).

Both need the device's ±0.3 % FIRE level and ERROR thresholds (fields `lv`, `thr` of M4's
`Device`), which the obligations now take as hypotheses. -/

namespace RecursiveLearning.Native.M4
open KernelR.Hybrid Set RecursiveLearning.Native RecursiveLearning.Native.Batch
  RecursiveLearning.Native.Lesson RecursiveLearning.Native.M4.Skew

/-- A quiet run followed by a run that reaches the end with given dates. -/
theorem reach_of_runs_reach {θ : Fin 1 → Parameters} {s v u : Snapshot 1} {l : List ℝ} {c : ℕ}
    (h1 : Runs θ s v 0) (h2 : Reach θ v u l c) : ∃ c', Reach θ s u l c' := by
  obtain ⟨e, he⟩ := h1
  obtain ⟨f, hf, -⟩ := h2
  refine ⟨(e.append f).moveCount, e.append f, ?_, rfl⟩
  rw [emissionTimes_single, execution_emissions_append, List.length_eq_zero_iff.mp he]
  rw [emissionTimes_single] at hf
  simpa using hf

/-- The summed gain of a rested cell in the tight box is at most `3 · 4.012`. -/
theorem batchDrive_le_cap {θ : Fin 1 → Parameters} {s : Snapshot 1}
    (box : @PhysicalBox 1 θ (3 / 1000)) (state : RestState θ s) (S : Finset Port) :
    batchDrive s S ≤ 3009 / 250 := by
  have each : ∀ q, Real.exp (s.x 0 (.z q)) ≤ 1003 / 250 := by
    intro q
    have c := (box.2 0 q).1
    unfold InRelativeBox at c
    have e : Real.exp (s.x 0 (.z q)) ≤ (θ 0).cap q := by
      have := state.caps q
      calc Real.exp (s.x 0 (.z q)) ≤ Real.exp (Real.log ((θ 0).cap q)) := Real.exp_le_exp.2 this
        _ = (θ 0).cap q := Real.exp_log (by linarith [c.1])
    linarith [c.2]
  unfold batchDrive
  calc ∑ q ∈ S, Real.exp (s.x 0 (.z q)) ≤ ∑ q : Port, Real.exp (s.x 0 (.z q)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun q _ _ => (Real.exp_pos _).le)
    _ ≤ ∑ _q : Port, (1003 / 250 : ℝ) := Finset.sum_le_sum fun q _ => each q
    _ = 3009 / 250 := by simp; norm_num

/-- **The silent branch at any recovery** (M1's settle-and-write does not involve `b`). -/
theorem batch_silent_any {θ : Fin 1 → Parameters} {level rest : ℝ} {s : Snapshot 1}
    {L : List Port} {later : List (Delivery 1)}
    (box : @PhysicalBox 1 θ (3 / 1000)) (config : BatchConfig θ level) (state : RestState θ s)
    (nd : L.Nodup) (queue : s.pending = batchQueue s.time L later) (wait : s.time + 24 ≤ rest)
    (laterDue : ∀ d ∈ later, rest ≤ d.due) (fires : ¬ BatchFires s L.toFinset level) :
    ∃ u, Runs θ s u 0 ∧ RestState θ u ∧ u.time = rest ∧ u.pending = later ∧
      u.x 0 .b = s.x 0 .b ∧
      (∀ q ∈ L, u.x 0 (.z q) = min (s.x 0 (.z q) + dose θ q) (Real.log ((θ 0).cap q))) ∧
      (∀ q ∉ L, u.x 0 (.z q) = s.x 0 (.z q)) := by
  have silent : ∀ t ∈ Icc s.time (s.time + 1),
      readyPulse (s.x 0 .q) (batchDrive s L.toFinset) s.time t < level := by
    intro t ht
    by_contra h
    exact fires ⟨t, ht, not_lt.mp h⟩
  obtain ⟨e, run, date, main, charge, raw, pend, gains, b, busy, idle⟩ :=
    batch_silent_entry box config state nd queue
      (fun d hd => by have := laterDue d hd; linarith) silent
  obtain ⟨exec, _⟩ := id run
  have inv := ParameterExecution.physical_invariant exec
    (cell_threshold_bounds config.cell config.fire) box state.physical
  have pulseLow : 1 / 10 ≤ readyPulse (s.x 0 .q) (batchDrive s L.toFinset) s.time
      (s.time + 1) := by
    have h₁ := mul_nonneg (sub_nonneg.mpr state.charge.1)
      (Real.exp_pos (-(1 / 2) * (s.time + 1 - s.time))).le
    have h₂ := mul_nonneg (batchDrive_nonneg s L.toFinset)
      (response_nonnegative (show (0 : ℝ) ≤ s.time + 1 - s.time by linarith))
    dsimp only [readyPulse]
    linarith
  obtain ⟨u, write, rested, uDate, uPend, inL, outL, ub⟩ :=
    Clip.settle_write_clipped box config e L rest nd inv main
      ⟨by rw [charge]; exact pulseLow, by rw [charge]; exact silent _ ⟨by linarith, le_rfl⟩⟩
      raw
      (fun q hq => by
        obtain ⟨mode, above, S, h₁, h₂, value⟩ := busy q hq
        exact ⟨mode, above, S, by rw [date]; linarith, by rw [date]; linarith, value⟩)
      idle (by rw [date]; linarith) (by rw [pend]; exact laterDue)
  refine ⟨u, run.append write, rested, uDate, by rw [uPend, pend], by rw [ub, b], ?_, ?_⟩
  · intro q hq; rw [inL q hq, gains q]
  · intro q hq; rw [outL q hq, gains q]

/-- **`SkewedFireStepBand` at the cap, proved**: late allowance `3/10`, any carried recovery. -/
theorem skewedFireStepBand_cap : SkewedFireStepBand (3 / 10) (11 / 10) := by
  intro θ level rest lo hi s S a p0 box config lvB thrB state recovery queue hp0 arr l0 l1 h0 h1
    below above H1 H2
  obtain ⟨u, tf, count, r, rested, date, pd, z, hlo, hhi, bl, bh, -⟩ :=
    skewedFireStepCarried (Bm := 11 / 10) box config lvB thrB state recovery.1 (min_le_left _ _)
      allowance_cap queue hp0 arr l0 l1 h0 h1 below (above_of_leader hp0 h0 h1 above) H1 H2
  refine ⟨u, tf, count, r, rested, date, pd, z, hlo, hhi, bl, ?_⟩
  exact bh.trans ((min_le_right _ _).trans (by linarith))

/-- **`SameDateStepWide`, proved**: M1's same-date step at any carried recovery. -/
theorem sameDateStepWide : SameDateStepWide := by
  intro θ level rest lo hi t s S z0 K fire k box config lvB thrB state recovery capCount cert corr
    bdd queue ht wait lat
  obtain ⟨v, run, rested, date, pd, z, b, -⟩ :=
    rest_wait (config.port 0) config.fire.1 state ht (by
      intro d hd
      rw [queue] at hd
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hd
      exact le_rfl)
  have corrv : Corr (gridOf θ z0 K) v k := fun p => (z p).trans (corr p)
  have drive := batchDrive_of_corr corrv S
  have hv := gridOf_valid config capCount
  cases hf : fire k S
  · -- silent
    have qv : v.pending = batchQueue v.time S.toList [] := by
      rw [pd, queue, date, batchQueue_eq]
    have nf : ¬ BatchFires v S.toList.toFinset level := by
      rw [Finset.toList_toFinset]
      exact not_batchFires_of_lt rested (by rw [drive]; exact (cert k bdd S).2 hf)
    obtain ⟨u, run2, rested2, date2, pend2, b2, inS, outS⟩ :=
      batch_silent_any (rest := rest) box config rested (Finset.nodup_toList S) qv (by rw [date]; exact wait)
        (fun d hd => by simp at hd) nf
    obtain ⟨count, r⟩ := reach_of_runs_emits run (Runs.emits run2)
    refine ⟨u, [], count, r, rested2, date2, pend2, fun p => ?_, b2.trans b, fun _ => rfl,
      fun h => by rw [hf] at h; cases h⟩
    rw [LessonSys.step_silent (D := (gridOf θ z0 K).sys fire) hf]
    unfold LessonSys.write
    by_cases hp : p ∈ S
    · rw [inS p (Finset.mem_toList.2 hp), corrv p]
      simp only [hp, ↓reduceIte]
      exact (gridOf θ z0 K).z_write hv p (bdd p) |>.trans rfl
    · rw [outS p (fun h => hp (Finset.mem_toList.1 h)), corrv p]
      simp only [hp, ↓reduceIte]
  · -- fire: the skewed step on one date, with lower latency bound `max lo (11/200)`
    obtain ⟨l0, l1, h0, h1, below, above⟩ := lat hf
    have lvl : 997 / 1000 ≤ level := by unfold InRelativeBox at lvB; linarith [lvB.1]
    have G := batchDrive_le_cap box rested S
    have below' : 1 / 10 + 1 / 10000 + batchDrive v S * response (max lo (11 / 200)) < level := by
      rcases le_total lo (11 / 200) with h | h
      · rw [max_eq_right h]; exact latLo_or3 G lvl
      · rw [max_eq_left h, drive]; exact below
    have qa : v.pending = arrivalQueue S (fun _ => t) := by rw [pd, queue]
    obtain ⟨p0, hp0⟩ : S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      have := (cert k bdd ∅).1 hf
      simp [Grid.score] at this
      linarith [config.fire.1]
    obtain ⟨u, tf, count, r2, rested2, date2, pend2, z2, ⟨q, hq, tlo⟩, thi, -, -, bsame⟩ :=
      skewedFireStepCarried (Λ := 0) (Bm := 11 / 10) (a := fun _ => t) (p0 := p0) (rest := rest)
        (lo := max lo (11 / 200)) (hi := hi) box config lvB thrB rested
        (by rw [b]; exact recovery.1) (min_le_left _ _) (by norm_num) qa hp0
        (fun p _ => ⟨by rw [date], by linarith⟩) (by norm_num [le_max_right])
        (max_le l1 (by norm_num)) h0 h1 below'
        (above_of_sameDate (t := t) (p0 := p0) h0 h1 (by rw [drive]; exact above))
        (fun p _ => by linarith) (fun p _ q _ => by
          have := le_max_right lo (11 / 200); linarith)
    have tlo' : t + max lo (11 / 200) < tf := tlo
    have bE : u.x 0 .b = v.x 0 .b := bsame (fun p _ => by
      have := le_max_right lo (11 / 200); show t + 1 / 20 ≤ tf; linarith)
    obtain ⟨count', r⟩ := reach_of_runs_reach run r2
    refine ⟨u, [tf], count', r, rested2, date2, pend2, fun p => ?_, bE.trans b,
      (fun h => by rw [hf] at h; cases h), fun _ => ⟨tf, rfl, ?_, thi⟩⟩
    · rw [LessonSys.step_fire (D := (gridOf θ z0 K).sys fire) hf, z2 p, corrv p]
    · have := le_max_left lo (11 / 200); linarith

end RecursiveLearning.Native.M4
