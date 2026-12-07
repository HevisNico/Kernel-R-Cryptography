import Training.NativeBatchWrite

/-! # M1, obligation O3: the multi-port write with clipping at the cap

As `Training/NativeBatchWrite.lean`, without any room hypothesis. The
ERROR write of a port is gated by `z_q < log cap_q`: when the gain reaches
its cap inside an ERROR section, the write stops and the gain stays on
the cap for the rest of the section. The flow is cut at that contact
(a *clip* event, which is not a jump), and continues with the gate closed.
Each batch gain ends at `min (z_q + dose_q) (log cap_q)`.

Sections: 1 the explicit flow with a per-port write gate (`Writing`);
2 the invariant, the conserved clipped plan `ctarget`, and the advance;
3 ERROR entry and exit; 4 event induction (ERROR entries, exits and clips
in time order) and the final wait; 5 obligation O3 (`settle_write_clipped`)
and the full M1 target `native_batch_step`. -/

namespace RecursiveLearning.Native.Batch.Clip
open KernelR.Hybrid Set MeasureTheory RecursiveLearning.Native RecursiveLearning.Native.Batch

/-! ## 1. The explicit flow with a write gate -/

/-- Port `q` writes: it is in ERROR and its gain is under the cap. -/
def Writing (θ : Fin 1 → Parameters) (s : Snapshot 1) (q : Port) : Prop :=
  s.aux 0 q = .error ∧ s.x 0 (.z q) < Real.log ((θ 0).cap q)

noncomputable instance (θ : Fin 1 → Parameters) (s : Snapshot 1) (q : Port) :
    Decidable (Writing θ s q) := by
  unfold Writing; infer_instance

/-- The gain of a sensor: it integrates eight times the sensor decrease
while in ERROR, and is constant otherwise. -/
noncomputable def settleGain (θ : Fin 1 → Parameters) (s : Snapshot 1) (q : Port) (t : ℝ) : ℝ :=
  if Writing θ s q then s.x 0 (.z q) + 8 * (s.x 0 (.m q) - refractorySensor θ s q t)
  else s.x 0 (.z q)

noncomputable def settleWork (θ : Fin 1 → Parameters) (s : Snapshot 1) (t : ℝ) : ℝ :=
  (∑ q : Port, if s.aux 0 q = .ready then 0 else sensorRate θ s q * refractorySensor θ s q t) +
  ∑ q : Port, if Writing θ s q then 8 * (θ 0).le q * refractorySensor θ s q t else 0

noncomputable def settleEnergy (θ : Fin 1 → Parameters) (s : Snapshot 1) (t : ℝ) : ℝ :=
  relax 10 100 (s.x 0 .energy) s.time t - linearConvolution 10 (settleWork θ s) s.time t

noncomputable def settleValues (θ : Fin 1 → Parameters) (s : Snapshot 1) (t : ℝ) : Values 1 :=
  fun _ c => match c with
  | .q => relax (1 / 2) (1 / 10) (s.x 0 .q) s.time t
  | .m q => refractorySensor θ s q t
  | .z q => settleGain θ s q t
  | .b => s.x 0 .b
  | .energy => settleEnergy θ s t

noncomputable def settleAt (θ : Fin 1 → Parameters) (s : Snapshot 1) (T : ℝ) : Snapshot 1 :=
  {s with time := T, x := settleValues θ s T}

noncomputable def settleRhs (θ : Fin 1 → Parameters) (s : Snapshot 1) (t : ℝ) : Coord → ℝ
  | .q => (1 / 2) * (1 / 10 - relax (1 / 2) (1 / 10) (s.x 0 .q) s.time t)
  | .m q => refractoryRhs θ s t (.m q)
  | .z q => if Writing θ s q then 8 * (θ 0).le q * refractorySensor θ s q t else 0
  | .b => 0
  | .energy => 10 * (100 - settleEnergy θ s t) - settleWork θ s t

theorem settleWork_continuous (θ : Fin 1 → Parameters) (s : Snapshot 1) :
    Continuous (settleWork θ s) := by
  have sensor := refractorySensor_continuous θ s
  unfold settleWork
  apply Continuous.add
  · apply continuous_finsetSum
    intro q _
    by_cases h : s.aux 0 q = .ready
    · simp only [h, ite_true]; fun_prop
    · simp only [h, ite_false]; exact continuous_const.mul (sensor q)
  · apply continuous_finsetSum
    intro q _
    by_cases h : Writing θ s q
    · simp only [h, ite_true]; exact continuous_const.mul (sensor q)
    · simp only [h, ite_false]; fun_prop

theorem settleEnergy_derivative (θ : Fin 1 → Parameters) (s : Snapshot 1) (t : ℝ) :
    HasDerivAt (settleEnergy θ s) (10 * (100 - settleEnergy θ s t) - settleWork θ s t) t := by
  exact ((relax_derivative 10 100 (s.x 0 .energy) s.time t).sub
    (linearConvolution_derivative (settleWork_continuous θ s) 10 s.time t)).congr_deriv
      (by dsimp only [settleEnergy]; ring)

theorem settleGain_derivative (θ : Fin 1 → Parameters) (s : Snapshot 1) (q : Port) (t : ℝ) :
    HasDerivAt (settleGain θ s q) (settleRhs θ s t (.z q)) t := by
  by_cases h : Writing θ s q
  · have d := ((refractorySensor_derivative θ s q t).const_sub (s.x 0 (.m q))).const_mul 8
      |>.const_add (s.x 0 (.z q))
    have f : settleGain θ s q =
        fun v => s.x 0 (.z q) + 8 * (s.x 0 (.m q) - refractorySensor θ s q v) := by
      funext v; simp [settleGain, h]
    rw [f]
    convert d using 1
    simp [settleRhs, refractoryRhs, h, h.1, sensorRate_error h.1]
    ring
  · have f : settleGain θ s q = fun _ => s.x 0 (.z q) := by
      funext v; simp [settleGain, h]
    rw [f]
    simpa [settleRhs, h] using hasDerivAt_const t (s.x 0 (.z q))

theorem settleValues_derivative (θ : Fin 1 → Parameters) (s : Snapshot 1) (t : ℝ)
    (i : Fin 1) (c : Coord) :
    HasDerivAt (fun v => settleValues θ s v i c) (settleRhs θ s t c) t := by
  cases c with
  | q =>
    have h := relax_derivative (1 / 2) (1 / 10) (s.x 0 .q) s.time t
    exact h
  | m q => exact refractorySensor_derivative θ s q t
  | z q => exact settleGain_derivative θ s q t
  | b => exact hasDerivAt_const t (s.x 0 .b)
  | energy => exact settleEnergy_derivative θ s t

theorem settleRhs_continuous (θ : Fin 1 → Parameters) (s : Snapshot 1) (c : Coord) :
    Continuous (fun t => settleRhs θ s t c) := by
  have sensor := refractorySensor_continuous θ s
  have work := settleWork_continuous θ s
  have energy : Continuous (settleEnergy θ s) :=
    continuous_iff_continuousAt.mpr fun t => (settleEnergy_derivative θ s t).continuousAt
  cases c with
  | q => simp only [settleRhs, relax]; fun_prop
  | m q => exact refractoryRhs_continuous θ s (.m q)
  | z q =>
    by_cases h : Writing θ s q
    · simp only [settleRhs, h, ite_true]; exact continuous_const.mul (sensor q)
    · simp only [settleRhs, h, ite_false]; fun_prop
  | b => simp only [settleRhs]; fun_prop
  | energy =>
    simp only [settleRhs]
    exact (continuous_const.mul (continuous_const.sub energy)).sub work

theorem settleValues_initial (θ : Fin 1 → Parameters) (s : Snapshot 1) :
    settleValues θ s s.time = s.x := by
  funext j c
  rw [Subsingleton.elim j 0]
  have sensor (q : Port) : refractorySensor θ s q s.time = s.x 0 (.m q) := by
    have h := congrFun (congrFun (refractoryValues_initial θ s) 0) (.m q)
    exact h
  cases c with
  | q => simp [settleValues, relax_initial]
  | m q => exact sensor q
  | z q =>
    by_cases h : Writing θ s q <;> simp [settleValues, settleGain, h, sensor q]
  | b => rfl
  | energy => simp [settleValues, settleEnergy, relax_initial, linearConvolution_initial]

/-- With the ERROR gates open (energy positive, gain under the cap), the
kernel field is the explicit one. -/
theorem settle_field {θ : Fin 1 → Parameters} {s : Snapshot 1} (hs : Quiet s) {t : ℝ}
    (gate : ∀ q, Writing θ s q →
      0 < settleEnergy θ s t ∧ settleGain θ s q t < Real.log ((θ 0).cap q))
    (i : Fin 1) (c : Coord) :
    field θ s (settleValues θ s t) t i c = settleRhs θ s t c := by
  rw [Subsingleton.elim i 0]
  have current0 (q : Port) : current s 0 q t = 0 := by simp [current, hs.raw q]
  have noMark (q : Port) : markAct θ s (settleValues θ s t) 0 q = 0 := by
    simp [markAct, hs.main]
  have errorEq (q : Port) : errorAct θ s (settleValues θ s t) 0 q =
      if Writing θ s q then 8 * (θ 0).le q * refractorySensor θ s q t else 0 := by
    by_cases h : Writing θ s q
    · have g := gate q h
      have g' : 0 < settleValues θ s t 0 .energy ∧
          settleValues θ s t 0 (.z q) < Real.log ((θ 0).cap q) := g
      simp only [errorAct, h.1, hs.main, ite_true, g'.1, g'.2, and_self, h]
      rfl
    · by_cases he : s.aux 0 q = .error
      · have hz : ¬ s.x 0 (.z q) < Real.log ((θ 0).cap q) := fun hz => h ⟨he, hz⟩
        have v : settleValues θ s t 0 (.z q) = s.x 0 (.z q) := by
          simp [settleValues, settleGain, h]
        simp [errorAct, v, hz, h]
      · simp [errorAct, he, h]
  have driveZero : drive s (settleValues θ s t) 0 t = 0 := by
    simp [drive, current0]
  have drain (q : Port) :
      (if s.aux 0 q = .ready then (θ 0).inputGain q * current s 0 q t
        else auxDrain (θ 0) (s.aux 0 q) q (settleValues θ s t 0 (.m q))) =
      if s.aux 0 q = .ready then 0 else sensorRate θ s q * refractorySensor θ s q t := by
    by_cases h : s.aux 0 q = .ready
    · simp [h, current0 q]
    · simp only [h, ite_false]
      rcases hm : s.aux 0 q with _ | _ | _ | _
      · exact absurd hm h
      · exact absurd hm (hs.no_mark q)
      · simp [auxDrain, sensorRate, protectedReadyRate, hm, settleValues]
      · simp [auxDrain, sensorRate, protectedReadyRate, hm, settleValues]
  cases c with
  | q => simp [field, hs.main, driveZero, settleRhs, settleValues]
  | m q =>
    by_cases h : s.aux 0 q = .ready
    · simp [field, h, current0 q, settleRhs, refractoryRhs, settleValues]
    · have d := drain q
      simp only [h, ite_false] at d
      simp only [field, h, ite_false, settleRhs, refractoryRhs, d]
      ring
  | z q => simp only [field, settleRhs]; exact errorEq q
  | b => simp [field, noMark, settleRhs]
  | energy =>
    have w : work θ s (settleValues θ s t) 0 t = settleWork θ s t := by
      simp only [work, hs.main, driveZero, drain, errorEq, noMark, Finset.sum_const_zero,
        add_zero, zero_add, settleWork]
    simp [field, w, settleRhs, settleValues]

/-- The explicit flow of the write regime, given the ERROR gates on the
open interval. No threshold is attached. -/
noncomputable def settleDynamics {θ : Fin 1 → Parameters} (s : Snapshot 1) {T : ℝ}
    (ht : s.time < T) (hs : Quiet s)
    (gate : ∀ t ∈ Ioo s.time T, ∀ q, Writing θ s q →
      0 < settleEnergy θ s t ∧ settleGain θ s q t < Real.log ((θ 0).cap q))
    (hp : ∀ d ∈ s.pending, T ≤ d.due) : FlowDynamics θ s (settleAt θ s T) where
  positive := ht
  path := settleValues θ s
  initial := settleValues_initial θ s
  final := rfl
  main_fixed := rfl
  aux_fixed := rfl
  raw_fixed := rfl
  queue_fixed := rfl
  continuous := fun i c => (continuous_iff_continuousAt.mpr fun t =>
    (settleValues_derivative θ s t i c).continuousAt).continuousOn
  integrable := by
    intro i c
    apply ((settleRhs_continuous θ s c).intervalIntegrable _ _).congr_uIoo
    intro t ht'
    rw [uIoo_of_lt (show s.time < (settleAt θ s T).time from ht)] at ht'
    exact (settle_field hs (gate t ht') i c).symm
  mark_integrable := by
    intro i q
    rw [Subsingleton.elim i 0]
    simp [markAct, hs.main]
  integral_eq := by
    intro t ht' i c
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun v _ => settleValues_derivative θ s v i c)
      ((settleRhs_continuous θ s c).intervalIntegrable s.time t)
    rw [settleValues_initial] at h
    have eq : (∫ v in s.time..t, field θ s (settleValues θ s v) v i c) =
        ∫ v in s.time..t, settleRhs θ s v c := by
      apply intervalIntegral.integral_congr_Ioo_of_le ht'.1
      intro v hv
      exact settle_field hs (gate v ⟨hv.1, hv.2.trans_le ht'.2⟩) i c
    rw [eq, h]
    ring
  raw_support := by
    intro i q o h
    rw [Subsingleton.elim i 0, hs.raw q] at h
    cases h
  pending_urgent := hp

/-! ## 2. The invariant, the clipped plan, and the advance -/

/-- The gain a sensor will hold once READY again, with clipping. -/
noncomputable def ctarget (θ : Fin 1 → Parameters) (s : Snapshot 1) (q : Port) : ℝ :=
  min (targetGain θ s q) (Real.log ((θ 0).cap q))

/-- A writing port whose unclipped plan crosses the cap: it will clip. -/
def Clipping (θ : Fin 1 → Parameters) (s : Snapshot 1) (q : Port) : Prop :=
  Writing θ s q ∧ Real.log ((θ 0).cap q) < targetGain θ s q

noncomputable instance (θ : Fin 1 → Parameters) (s : Snapshot 1) (q : Port) :
    Decidable (Clipping θ s q) := by
  unfold Clipping; infer_instance

/-- The sensor level at which a clipping port reaches its cap. -/
noncomputable def clipLevel (θ : Fin 1 → Parameters) (s : Snapshot 1) (q : Port) : ℝ :=
  (θ 0).thresholds.auxReady q + (targetGain θ s q - Real.log ((θ 0).cap q)) / 8

noncomputable def clipNext (θ : Fin 1 → Parameters) (s : Snapshot 1) (q : Port) : ℝ :=
  s.time + decayTime (s.x 0 (.m q)) (clipLevel θ s q) ((θ 0).le q)

structure Settling (θ : Fin 1 → Parameters) (level D : ℝ) (s : Snapshot 1) : Prop where
  quiet : Quiet s
  charge : 1 / 10 ≤ s.x 0 .q ∧ s.x 0 .q < level
  ready : ∀ q, s.aux 0 q = .ready → 1 / 200 ≤ s.x 0 (.m q) ∧ s.x 0 (.m q) ≤ 2 / 25
  silent : ∀ q, s.aux 0 q = .silent →
    (θ 0).thresholds.error q ≤ s.x 0 (.m q) ∧ s.x 0 (.m q) ≤ 1
  error : ∀ q, s.aux 0 q = .error →
    (θ 0).thresholds.auxReady q ≤ s.x 0 (.m q) ∧ s.x 0 (.m q) ≤ 1
  energy : 50 ≤ s.x 0 .energy ∧ s.x 0 .energy ≤ 100
  gain : ∀ q, s.x 0 (.z q) ≤ Real.log ((θ 0).cap q)
  time : s.time ≤ D
  dates : ∀ q, s.aux 0 q ≠ .ready → sensorReady θ s q ≤ D

structure SSame (θ : Fin 1 → Parameters) (s s' : Snapshot 1) : Prop where
  target : ∀ q, ctarget θ s' q = ctarget θ s q
  recovery : s'.x 0 .b = s.x 0 .b
  queue : s'.pending = s.pending

theorem SSame.refl (θ : Fin 1 → Parameters) (s : Snapshot 1) : SSame θ s s :=
  ⟨fun _ => rfl, rfl, rfl⟩

theorem SSame.trans {θ : Fin 1 → Parameters} {s s' s'' : Snapshot 1}
    (h : SSame θ s s') (k : SSame θ s' s'') : SSame θ s s'' :=
  ⟨fun q => (k.target q).trans (h.target q), k.recovery.trans h.recovery, k.queue.trans h.queue⟩

theorem settle_dates {θ ε level D} {s : Snapshot 1} (box : @PhysicalBox 1 θ ε)
    (config : BatchConfig θ level) (inv : Settling θ level D s) (q : Port)
    (busy : s.aux 0 q ≠ .ready) :
    s.time ≤ sensorNext θ s q ∧ sensorNext θ s q ≤ sensorReady θ s q := by
  obtain ⟨l₁, l₂, l₃, _⟩ := levels_of_config config q
  have rates := box.rates_positive 0 q
  rcases hm : s.aux 0 q with _ | _ | _ | _
  · exact absurd hm busy
  · exact absurd hm (inv.quiet.no_mark q)
  · rw [sensorReady_silent hm, sensorNext_silent hm]
    constructor
    · linarith [decayTime_nonneg (by linarith) rates.2.1 (inv.silent q hm).1]
    · linarith [decayTime_nonneg (show 0 < (θ 0).thresholds.auxReady q by linarith) rates.2.2
        l₂.le]
  · rw [sensorReady_error hm, sensorNext_error hm]
    exact ⟨by linarith [decayTime_nonneg (by linarith) rates.2.2 (inv.error q hm).1], le_rfl⟩

/-- A clipping port clips strictly after now and no later than its exit. -/
theorem clip_dates {θ ε level D} {s : Snapshot 1} (box : @PhysicalBox 1 θ ε)
    (config : BatchConfig θ level) (_inv : Settling θ level D s) {q : Port}
    (h : Clipping θ s q) :
    s.time < clipNext θ s q ∧ clipNext θ s q ≤ sensorNext θ s q ∧
      (θ 0).thresholds.auxReady q < clipLevel θ s q ∧ clipLevel θ s q < s.x 0 (.m q) := by
  obtain ⟨⟨he, hz⟩, hover⟩ := h
  obtain ⟨l₁, _, _, _⟩ := levels_of_config config q
  have rp := (box.rates_positive 0 q).2.2
  have tg := targetGain_error (θ := θ) he
  have lvl₁ : (θ 0).thresholds.auxReady q < clipLevel θ s q := by
    unfold clipLevel; linarith
  have lvl₂ : clipLevel θ s q < s.x 0 (.m q) := by
    unfold clipLevel; rw [tg] at hover ⊢; linarith
  have lp : 0 < clipLevel θ s q := by linarith
  refine ⟨?_, ?_, lvl₁, lvl₂⟩
  · unfold clipNext decayTime
    have : 0 < Real.log (s.x 0 (.m q) / clipLevel θ s q) :=
      Real.log_pos ((one_lt_div lp).mpr lvl₂)
    have := div_pos this rp
    linarith
  · rw [sensorNext_error he]
    unfold clipNext decayTime
    have mono : Real.log (s.x 0 (.m q) / clipLevel θ s q) ≤
        Real.log (s.x 0 (.m q) / (θ 0).thresholds.auxReady q) := by
      apply Real.log_le_log (div_pos (by linarith) lp)
      exact div_le_div_of_nonneg_left (by linarith) (by linarith) lvl₁.le
    have := div_le_div_of_nonneg_right mono rp.le
    linarith

theorem settleAt_sensor_ready {θ : Fin 1 → Parameters} {s : Snapshot 1} {τ : ℝ} {q : Port}
    (h : s.aux 0 q = .ready) :
    (settleAt θ s τ).x 0 (.m q) = relax (1 / 2) (1 / 40) (s.x 0 (.m q)) s.time τ := by
  simp [settleAt, settleValues, refractorySensor, h]

theorem settleAt_sensor_silent {θ : Fin 1 → Parameters} {s : Snapshot 1} {τ : ℝ} {q : Port}
    (h : s.aux 0 q = .silent) :
    (settleAt θ s τ).x 0 (.m q) = s.x 0 (.m q) * Real.exp (-(θ 0).ls q * (τ - s.time)) := by
  simp [settleAt, settleValues, refractorySensor, sensorRate, protectedReadyRate, h]

theorem settleAt_sensor_error {θ : Fin 1 → Parameters} {s : Snapshot 1} {τ : ℝ} {q : Port}
    (h : s.aux 0 q = .error) :
    (settleAt θ s τ).x 0 (.m q) = s.x 0 (.m q) * Real.exp (-(θ 0).le q * (τ - s.time)) := by
  simp [settleAt, settleValues, refractorySensor, sensorRate, protectedReadyRate, h]

theorem sensor_error_value {θ : Fin 1 → Parameters} {s : Snapshot 1} {t : ℝ} {q : Port}
    (h : s.aux 0 q = .error) :
    refractorySensor θ s q t = s.x 0 (.m q) * Real.exp (-(θ 0).le q * (t - s.time)) := by
  simp [refractorySensor, sensorRate, protectedReadyRate, h]

theorem settle_busy_bounds {θ ε level D} {s : Snapshot 1} (box : @PhysicalBox 1 θ ε)
    (config : BatchConfig θ level) (inv : Settling θ level D s) (q : Port)
    (busy : s.aux 0 q ≠ .ready) {v : ℝ} (hv : s.time ≤ v) :
    0 ≤ refractorySensor θ s q v ∧ refractorySensor θ s q v ≤ 1 ∧
      0 ≤ sensorRate θ s q ∧ sensorRate θ s q ≤ 11 := by
  obtain ⟨l₁, l₂, _, _⟩ := levels_of_config config q
  have rates := box.rates_positive 0 q
  have up := box.coarse_upper 0 q
  have m : 0 ≤ s.x 0 (.m q) ∧ s.x 0 (.m q) ≤ 1 ∧ 0 ≤ sensorRate θ s q ∧
      sensorRate θ s q ≤ 11 := by
    rcases hm : s.aux 0 q with _ | _ | _ | _
    · exact absurd hm busy
    · exact absurd hm (inv.quiet.no_mark q)
    · rw [sensorRate_silent hm]
      exact ⟨by linarith [(inv.silent q hm).1], (inv.silent q hm).2, rates.2.1.le,
        by linarith [up.2.2.1]⟩
    · rw [sensorRate_error hm]
      exact ⟨by linarith [(inv.error q hm).1], (inv.error q hm).2, rates.2.2.le, up.2.2.2.1⟩
  have value : refractorySensor θ s q v =
      s.x 0 (.m q) * Real.exp (-sensorRate θ s q * (v - s.time)) := by
    simp [refractorySensor, busy]
  rw [value]
  exact ⟨mul_nonneg m.1 (Real.exp_pos _).le, decay_upper m.2.1 (by norm_num) m.2.2.1
    (sub_nonneg.mpr hv), m.2.2⟩

theorem settle_reserve {θ ε level D} {s : Snapshot 1} (box : @PhysicalBox 1 θ ε)
    (config : BatchConfig θ level) (inv : Settling θ level D s) {t : ℝ} (ht : s.time ≤ t) :
    50 ≤ settleEnergy θ s t ∧ settleEnergy θ s t ≤ 100 := by
  apply reserve_of_derivative ht (settleWork_continuous θ s) (settleEnergy_derivative θ s)
  · simpa [settleEnergy, linearConvolution_initial, relax_initial] using inv.energy
  · intro v hv
    have term₁ (q : Port) : 0 ≤ (if s.aux 0 q = .ready then 0 else
        sensorRate θ s q * refractorySensor θ s q v) ∧
        (if s.aux 0 q = .ready then 0 else sensorRate θ s q * refractorySensor θ s q v) ≤ 11 := by
      by_cases h : s.aux 0 q = .ready
      · simp [h]
      · obtain ⟨m₀, m₁, r₀, r₁⟩ := settle_busy_bounds box config inv q h hv.1
        simp only [h, ite_false]
        exact ⟨mul_nonneg r₀ m₀, by nlinarith⟩
    have term₂ (q : Port) : 0 ≤ (if Writing θ s q then
        8 * (θ 0).le q * refractorySensor θ s q v else 0) ∧
        (if Writing θ s q then 8 * (θ 0).le q * refractorySensor θ s q v else 0) ≤ 88 := by
      by_cases h : Writing θ s q
      · have busy : s.aux 0 q ≠ .ready := by rw [h.1]; decide
        obtain ⟨m₀, m₁, _, _⟩ := settle_busy_bounds box config inv q busy hv.1
        have r₀ := (box.rates_positive 0 q).2.2
        have r₁ := (box.coarse_upper 0 q).2.2.2.1
        simp only [h, ite_true]
        exact ⟨by positivity, by nlinarith⟩
      · simp [h]
    have s₁ := Finset.sum_le_sum (s := (Finset.univ : Finset Port)) fun q _ => (term₁ q).2
    have s₂ := Finset.sum_le_sum (s := (Finset.univ : Finset Port)) fun q _ => (term₂ q).2
    have n₁ := Finset.sum_nonneg (s := (Finset.univ : Finset Port)) fun q _ => (term₁ q).1
    have n₂ := Finset.sum_nonneg (s := (Finset.univ : Finset Port)) fun q _ => (term₂ q).1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s₁ s₂
    unfold settleWork
    constructor <;> norm_num at s₁ s₂ ⊢ <;> linarith

/-- A flow keeps the event dates of the busy sensors. -/
theorem settle_advance_dates {θ ε level D} {s : Snapshot 1} (box : @PhysicalBox 1 θ ε)
    (config : BatchConfig θ level) (inv : Settling θ level D s) (τ : ℝ) :
    ∀ q, s.aux 0 q ≠ .ready →
      sensorNext θ (settleAt θ s τ) q = sensorNext θ s q ∧
      sensorReady θ (settleAt θ s τ) q = sensorReady θ s q := by
  have ht : (settleAt θ s τ).time = τ := rfl
  intro q busy
  obtain ⟨l₁, l₂, _, _⟩ := levels_of_config config q
  have rates := box.rates_positive 0 q
  rcases hm : s.aux 0 q with _ | _ | _ | _
  · exact absurd hm busy
  · exact absurd hm (inv.quiet.no_mark q)
  · have next : sensorNext θ (settleAt θ s τ) q = sensorNext θ s q := by
      rw [sensorNext_silent (s := settleAt θ s τ) hm, sensorNext_silent hm,
        settleAt_sensor_silent hm, decayTime_shift
          (by linarith [(inv.silent q hm).1]) (by linarith) rates.2.1, ht]
      ring
    exact ⟨next, by rw [sensorReady_silent (s := settleAt θ s τ) hm, sensorReady_silent hm,
      next]⟩
  · have next : sensorNext θ (settleAt θ s τ) q = sensorNext θ s q := by
      rw [sensorNext_error (s := settleAt θ s τ) hm, sensorNext_error hm,
        settleAt_sensor_error hm, decayTime_shift (by linarith [(inv.error q hm).1])
          (by linarith) rates.2.2, ht]
      ring
    exact ⟨next, by rw [sensorReady_error (s := settleAt θ s τ) hm, sensorReady_error hm,
      next]⟩

/-- The gain of a writing port along the flow, below its clip date. -/
theorem writing_gain_bound {θ ε level D} {s : Snapshot 1} (box : @PhysicalBox 1 θ ε)
    (config : BatchConfig θ level) (inv : Settling θ level D s) {q : Port}
    (h : Writing θ s q) {t : ℝ}
    (exit : t - s.time ≤ decayTime (s.x 0 (.m q)) ((θ 0).thresholds.auxReady q) ((θ 0).le q))
    (clip : Clipping θ s q → t - s.time ≤ decayTime (s.x 0 (.m q)) (clipLevel θ s q) ((θ 0).le q)) :
    settleGain θ s q t ≤ Real.log ((θ 0).cap q) ∧
      ((t - s.time < decayTime (s.x 0 (.m q)) ((θ 0).thresholds.auxReady q) ((θ 0).le q) ∧
        (Clipping θ s q → t - s.time < decayTime (s.x 0 (.m q)) (clipLevel θ s q) ((θ 0).le q))) →
        settleGain θ s q t < Real.log ((θ 0).cap q)) := by
  obtain ⟨l₁, _, _, _⟩ := levels_of_config config q
  have rp := (box.rates_positive 0 q).2.2
  have m0 : 0 < s.x 0 (.m q) := by linarith [(inv.error q h.1).1]
  have tg := targetGain_error (θ := θ) h.1
  have g : settleGain θ s q t = targetGain θ s q -
      8 * (refractorySensor θ s q t - (θ 0).thresholds.auxReady q) := by
    simp only [settleGain, h, ite_true]; rw [tg]; ring
  rw [g, sensor_error_value h.1]
  by_cases hc : Clipping θ s q
  · obtain ⟨_, lvl₁, lvl₂⟩ := (clip_dates box config inv hc).2
    have lp : 0 < clipLevel θ s q := by linarith
    have def_ : clipLevel θ s q = (θ 0).thresholds.auxReady q +
        (targetGain θ s q - Real.log ((θ 0).cap q)) / 8 := rfl
    refine ⟨?_, fun hlt => ?_⟩
    · have := decay_ge m0 lp rp (clip hc); linarith
    · have := decay_above m0 lp rp (hlt.2 hc); linarith
  · have le : targetGain θ s q ≤ Real.log ((θ 0).cap q) := by
      by_contra hn; exact hc ⟨h, lt_of_not_ge hn⟩
    refine ⟨?_, fun hlt => ?_⟩
    · have := decay_ge m0 (by linarith) rp exit; linarith
    · have := decay_above m0 (by linarith) rp hlt.1; linarith

/-- The cell flows up to any date before its next ERROR entry, exit or clip. -/
theorem settle_advance {θ ε level D} {s : Snapshot 1} {τ : ℝ} (box : @PhysicalBox 1 θ ε)
    (config : BatchConfig θ level) (inv : Settling θ level D s) (lt : s.time < τ)
    (before : τ ≤ D) (sensor : ∀ q, s.aux 0 q ≠ .ready → τ ≤ sensorNext θ s q)
    (clip : ∀ q, Clipping θ s q → τ ≤ clipNext θ s q)
    (pend : ∀ d ∈ s.pending, τ ≤ d.due) :
    Nonempty (ParameterFlow θ s (settleAt θ s τ)) ∧ Settling θ level D (settleAt θ s τ) ∧
      SSame θ s (settleAt θ s τ) := by
  have silentGap (q : Port) (hm : s.aux 0 q = .silent) :
      τ - s.time ≤ decayTime (s.x 0 (.m q)) ((θ 0).thresholds.error q) ((θ 0).ls q) := by
    have h := sensor q (by rw [hm]; decide)
    rw [sensorNext_silent hm] at h
    linarith
  have errorGap (q : Port) (hm : s.aux 0 q = .error) :
      τ - s.time ≤ decayTime (s.x 0 (.m q)) ((θ 0).thresholds.auxReady q) ((θ 0).le q) := by
    have h := sensor q (by rw [hm]; decide)
    rw [sensorNext_error hm] at h
    linarith
  have clipGap (q : Port) (hc : Clipping θ s q) :
      τ - s.time ≤ decayTime (s.x 0 (.m q)) (clipLevel θ s q) ((θ 0).le q) := by
    have h := clip q hc
    unfold clipNext at h
    linarith
  have qBand (t : ℝ) (ht : s.time ≤ t) :
      relax (1 / 2) (1 / 10) (s.x 0 .q) s.time t ∈ Icc (1 / 10) (s.x 0 .q) :=
    relax_mem_band (by norm_num) ht ⟨inv.charge.1, le_rfl⟩ ⟨le_rfl, inv.charge.1⟩
  have readyBand (q : Port) (hm : s.aux 0 q = .ready) (t : ℝ) (ht : s.time ≤ t) :
      relax (1 / 2) (1 / 40) (s.x 0 (.m q)) s.time t ∈ Icc (1 / 200) (2 / 25) :=
    relax_mem_band (by norm_num) ht (inv.ready q hm) ⟨by norm_num, by norm_num⟩
  have gate (t : ℝ) (ht : t ∈ Ioo s.time τ) (q : Port) (hw : Writing θ s q) :
      0 < settleEnergy θ s t ∧ settleGain θ s q t < Real.log ((θ 0).cap q) := by
    refine ⟨by linarith [(settle_reserve box config inv ht.1.le).1], ?_⟩
    exact (writing_gain_bound box config inv hw (by linarith [errorGap q hw.1, ht.2])
      (fun hc => by linarith [clipGap q hc, ht.2])).2
      ⟨by linarith [errorGap q hw.1, ht.2], fun hc => by linarith [clipGap q hc, ht.2]⟩
  have flow : ParameterFlow θ s (settleAt θ s τ) := {
    toFlowDynamics := settleDynamics s lt inv.quiet gate pend
    guards := by
      intro t ht
      have ht₁ : s.time ≤ t := ht.1
      have ht₂ : t < τ := ht.2
      constructor
      · intro i
        rw [Subsingleton.elim i 0]
        have hm := inv.quiet.main
        simp only [hm]
        show settleValues θ s t 0 .q < (θ 0).thresholds.fire
        rw [config.cell.fire]
        exact lt_of_le_of_lt (qBand t ht₁).2 inv.charge.2
      · intro i q
        rw [Subsingleton.elim i 0]
        obtain ⟨l₁, l₂, l₃, _⟩ := levels_of_config config q
        have rates := box.rates_positive 0 q
        rcases hm : s.aux 0 q with _ | _ | _ | _
        · show settleValues θ s t 0 (.m q) < (θ 0).thresholds.mark q
          rw [config.cell.mark q]
          have v : settleValues θ s t 0 (.m q) = relax (1 / 2) (1 / 40) (s.x 0 (.m q)) s.time t := by
            simp [settleValues, refractorySensor, hm]
          rw [v]
          linarith [(readyBand q hm t ht₁).2]
        · exact absurd hm (inv.quiet.no_mark q)
        · show (θ 0).thresholds.error q < settleValues θ s t 0 (.m q)
          have v : settleValues θ s t 0 (.m q) =
              s.x 0 (.m q) * Real.exp (-(θ 0).ls q * (t - s.time)) := by
            simp [settleValues, refractorySensor, sensorRate, protectedReadyRate, hm]
          rw [v]
          exact decay_above (by linarith [(inv.silent q hm).1]) (by linarith) rates.2.1
            (by linarith [silentGap q hm])
        · show (θ 0).thresholds.auxReady q < settleValues θ s t 0 (.m q)
          have v : settleValues θ s t 0 (.m q) =
              s.x 0 (.m q) * Real.exp (-(θ 0).le q * (t - s.time)) := by
            simp [settleValues, refractorySensor, sensorRate, protectedReadyRate, hm]
          rw [v]
          exact decay_above (by linarith [(inv.error q hm).1]) (by linarith) rates.2.2
            (by linarith [errorGap q hm]) }
  have dates := settle_advance_dates box config inv τ
  have same : SSame θ s (settleAt θ s τ) := by
    refine ⟨fun q => ?_, rfl, rfl⟩
    unfold ctarget
    rcases hm : s.aux 0 q with _ | _ | _ | _
    · rw [targetGain_ready (s := settleAt θ s τ) hm, targetGain_ready hm]
      have hw : ¬ Writing θ s q := fun h => by rw [h.1] at hm; cases hm
      simp [settleAt, settleValues, settleGain, hw]
    · exact absurd hm (inv.quiet.no_mark q)
    · rw [targetGain_silent (s := settleAt θ s τ) hm, targetGain_silent hm]
      have hw : ¬ Writing θ s q := fun h => by rw [h.1] at hm; cases hm
      simp [settleAt, settleValues, settleGain, hw]
    · rw [targetGain_error (s := settleAt θ s τ) hm, targetGain_error hm]
      by_cases hw : Writing θ s q
      · simp only [settleAt, settleValues, settleGain, hw, ite_true]
        ring_nf
      · obtain ⟨l₁, _, _, _⟩ := levels_of_config config q
        have zc : s.x 0 (.z q) = Real.log ((θ 0).cap q) :=
          le_antisymm (inv.gain q) (not_lt.mp fun hz => hw ⟨hm, hz⟩)
        have zτ : (settleAt θ s τ).x 0 (.z q) = s.x 0 (.z q) := by
          simp [settleAt, settleValues, settleGain, hw]
        have mτ : (θ 0).thresholds.auxReady q ≤ (settleAt θ s τ).x 0 (.m q) := by
          rw [settleAt_sensor_error hm]
          exact decay_ge (by linarith [(inv.error q hm).1]) (by linarith)
            (box.rates_positive 0 q).2.2 (errorGap q hm)
        rw [zτ, zc, min_eq_right (by linarith), min_eq_right (by linarith [(inv.error q hm).1])]
  refine ⟨⟨flow⟩, ?_, same⟩
  exact {
    quiet := ⟨inv.quiet.main, inv.quiet.no_mark, inv.quiet.raw⟩
    charge := by
      have h := qBand τ lt.le
      exact ⟨h.1, lt_of_le_of_lt h.2 inv.charge.2⟩
    ready := fun q hm' => by
      have hm : s.aux 0 q = .ready := hm'
      rw [settleAt_sensor_ready hm]
      exact readyBand q hm τ lt.le
    silent := fun q hm' => by
      have hm : s.aux 0 q = .silent := hm'
      obtain ⟨l₁, l₂, l₃, _⟩ := levels_of_config config q
      rw [settleAt_sensor_silent hm]
      exact ⟨decay_ge (by linarith [(inv.silent q hm).1]) (by linarith)
          (box.rates_positive 0 q).2.1 (silentGap q hm),
        decay_upper (inv.silent q hm).2 (by norm_num) (box.rates_positive 0 q).2.1.le
          (by linarith)⟩
    error := fun q hm' => by
      have hm : s.aux 0 q = .error := hm'
      obtain ⟨l₁, l₂, l₃, _⟩ := levels_of_config config q
      rw [settleAt_sensor_error hm]
      exact ⟨decay_ge (by linarith [(inv.error q hm).1]) (by linarith)
          (box.rates_positive 0 q).2.2 (errorGap q hm),
        decay_upper (inv.error q hm).2 (by norm_num) (box.rates_positive 0 q).2.2.le
          (by linarith)⟩
    energy := settle_reserve box config inv lt.le
    gain := fun q => by
      by_cases hw : Writing θ s q
      · exact (writing_gain_bound box config inv hw (errorGap q hw.1) (clipGap q)).1
      · have : (settleAt θ s τ).x 0 (.z q) = s.x 0 (.z q) := by
          simp [settleAt, settleValues, settleGain, hw]
        rw [this]; exact inv.gain q
    time := before
    dates := fun q hq => by
      rw [(dates q hq).2]
      exact inv.dates q hq }

/-! ## 3. Counting events; ERROR entry and exit -/

/-- The events still ahead of a port: SILENT has an entry, an exit and
possibly a clip; an ERROR port has its exit and possibly a clip. -/
noncomputable def clipWeight (θ : Fin 1 → Parameters) (s : Snapshot 1) (q : Port) : ℕ :=
  if s.aux 0 q = .silent then 3 else if Clipping θ s q then 2 else if s.aux 0 q = .error then 1
  else 0

noncomputable def settleCount (θ : Fin 1 → Parameters) (s : Snapshot 1) : ℕ :=
  ∑ q : Port, clipWeight θ s q

theorem clipWeight_le_two {θ : Fin 1 → Parameters} {s : Snapshot 1} {q : Port}
    (h : s.aux 0 q ≠ .silent) : clipWeight θ s q ≤ 2 := by
  unfold clipWeight
  simp only [h, ite_false]
  split_ifs <;> omega

theorem clipWeight_other {θ : Fin 1 → Parameters} {s : Snapshot 1} {q q' : Port} (mode : AuxMode)
    (h : q' ≠ q) : clipWeight θ (setAux s 0 q mode) q' = clipWeight θ s q' := by
  have tg : targetGain θ (setAux s 0 q mode) q' = targetGain θ s q' := targetGain_other mode h
  have ax : (setAux s 0 q mode).aux 0 q' = s.aux 0 q' := setAux_other s mode h
  have cl : Clipping θ (setAux s 0 q mode) q' ↔ Clipping θ s q' := by
    unfold Clipping Writing
    rw [tg, ax]
    rfl
  unfold clipWeight
  rw [ax]
  simp only [cl]

theorem settleCount_lt_of {θ : Fin 1 → Parameters} {s s' : Snapshot 1} {q : Port}
    (le : ∀ q', clipWeight θ s' q' ≤ clipWeight θ s q')
    (lt : clipWeight θ s' q < clipWeight θ s q) : settleCount θ s' < settleCount θ s :=
  Finset.sum_lt_sum (fun q' _ => le q') ⟨q, Finset.mem_univ q, lt⟩

theorem settleCount_le_of {θ : Fin 1 → Parameters} {s s' : Snapshot 1}
    (le : ∀ q', clipWeight θ s' q' ≤ clipWeight θ s q') : settleCount θ s' ≤ settleCount θ s :=
  Finset.sum_le_sum fun q' _ => le q'

/-- A flow never adds an event. -/
theorem flow_weight_le {θ ε level D} {s : Snapshot 1} (_box : @PhysicalBox 1 θ ε)
    (_inv : Settling θ level D s) (τ : ℝ) (q : Port) :
    clipWeight θ (settleAt θ s τ) q ≤ clipWeight θ s q := by
  have ax : (settleAt θ s τ).aux 0 q = s.aux 0 q := rfl
  have keep : Clipping θ (settleAt θ s τ) q → Clipping θ s q := by
    rintro ⟨⟨he, hz⟩, hover⟩
    have he' : s.aux 0 q = .error := he
    by_cases hw : Writing θ s q
    · have tg : targetGain θ (settleAt θ s τ) q = targetGain θ s q := by
        rw [targetGain_error (s := settleAt θ s τ) he', targetGain_error he']
        simp only [settleAt, settleValues, settleGain, hw, ite_true]
        ring
      exact ⟨hw, by rw [← tg]; exact hover⟩
    · exfalso
      have zτ : (settleAt θ s τ).x 0 (.z q) = s.x 0 (.z q) := by
        simp [settleAt, settleValues, settleGain, hw]
      rw [zτ] at hz
      exact hw ⟨he', hz⟩
  unfold clipWeight
  rw [ax]
  by_cases hs : s.aux 0 q = .silent
  · simp [hs]
  · simp only [hs, ite_false]
    by_cases hc : Clipping θ s q
    · simp only [hc, ite_true]
      split_ifs <;> omega
    · have hc' : ¬ Clipping θ (settleAt θ s τ) q := fun h => hc (keep h)
      simp only [hc, hc', ite_false]
      exact le_rfl

/-- A flow to the clip date of a clipping port removes its clip. -/
theorem flow_weight_clip {θ ε level D} {s : Snapshot 1} (box : @PhysicalBox 1 θ ε)
    (config : BatchConfig θ level) (inv : Settling θ level D s) {q : Port}
    (hc : Clipping θ s q) :
    clipWeight θ (settleAt θ s (clipNext θ s q)) q < clipWeight θ s q ∧
      (settleAt θ s (clipNext θ s q)).x 0 (.z q) = Real.log ((θ 0).cap q) := by
  obtain ⟨_, _, lvl₁, lvl₂⟩ := clip_dates box config inv hc
  have hw := hc.1
  obtain ⟨l₁, _, _, _⟩ := levels_of_config config q
  have rp := (box.rates_positive 0 q).2.2
  have m0 : 0 < s.x 0 (.m q) := by linarith [(inv.error q hw.1).1]
  have at_ : refractorySensor θ s q (clipNext θ s q) = clipLevel θ s q := by
    rw [sensor_error_value hw.1]
    unfold clipNext
    rw [add_sub_cancel_left]
    exact decay_at m0 (by linarith) rp
  have tg := targetGain_error (θ := θ) hw.1
  have zc : (settleAt θ s (clipNext θ s q)).x 0 (.z q) = Real.log ((θ 0).cap q) := by
    simp only [settleAt, settleValues, settleGain, hw, ite_true]
    rw [at_]
    unfold clipLevel
    rw [tg]
    ring
  refine ⟨?_, zc⟩
  have hs : s.aux 0 q ≠ .silent := by rw [hw.1]; decide
  have notW : ¬ Writing θ (settleAt θ s (clipNext θ s q)) q := fun h => by
    have := h.2; rw [zc] at this; exact lt_irrefl _ this
  have notC : ¬ Clipping θ (settleAt θ s (clipNext θ s q)) q := fun h => notW h.1
  unfold clipWeight
  have ax : (settleAt θ s (clipNext θ s q)).aux 0 q = s.aux 0 q := rfl
  rw [ax]
  simp only [hs, hc, notC, ite_false, ite_true]
  split_ifs <;> omega

theorem settle_jump_error {θ ε level D} {s : Snapshot 1} {q : Port} (box : @PhysicalBox 1 θ ε)
    (config : BatchConfig θ level) (inv : Settling θ level D s) (hm : s.aux 0 q = .silent)
    (due : sensorNext θ s q = s.time) :
    Runs θ s (setAux s 0 q .error) 0 ∧ Settling θ level D (setAux s 0 q .error) ∧
      settleCount θ (setAux s 0 q .error) < settleCount θ s ∧
      SSame θ s (setAux s 0 q .error) := by
  obtain ⟨l₁, l₂, l₃, l₄⟩ := levels_of_config config q
  have rates := box.rates_positive 0 q
  have zero : decayTime (s.x 0 (.m q)) ((θ 0).thresholds.error q) ((θ 0).ls q) = 0 := by
    rw [sensorNext_silent hm] at due
    linarith
  have contact : s.x 0 (.m q) = (θ 0).thresholds.error q :=
    decayTime_zero (by linarith [(inv.silent q hm).1]) (by linarith) rates.2.1 zero
  have hs' := setAux_same s q .error
  have other (q' : Port) (h : q' ≠ q) := setAux_other s .error h
  have readyEq : sensorReady θ (setAux s 0 q .error) q = sensorReady θ s q := by
    rw [sensorReady_error hs', sensorNext_error hs', sensorReady_silent hm, due]
    show s.time + decayTime (s.x 0 (.m q)) _ _ = _
    rw [contact]
  have readyOther (q' : Port) (h : q' ≠ q) :
      sensorReady θ (setAux s 0 q .error) q' = sensorReady θ s q' :=
    sensorReady_congr rfl rfl (other q' h)
  have same : SSame θ s (setAux s 0 q .error) := by
    refine ⟨fun q' => ?_, rfl, rfl⟩
    unfold ctarget
    by_cases h : q' = q
    · subst q'
      rw [targetGain_error hs', targetGain_silent hm]
      show min (s.x 0 (.z q) + 8 * (s.x 0 (.m q) - _)) _ = _
      rw [contact]
      rfl
    · rw [targetGain_other .error h]
  have count : settleCount θ (setAux s 0 q .error) < settleCount θ s := by
    refine settleCount_lt_of (q := q) (fun q' => ?_) ?_
    · by_cases h : q' = q
      · subst q'
        have : clipWeight θ s q = 3 := by simp [clipWeight, hm]
        rw [this]
        exact (clipWeight_le_two (by rw [hs']; decide)).trans (by norm_num)
      · rw [clipWeight_other .error h]
    · have : clipWeight θ s q = 3 := by simp [clipWeight, hm]
      rw [this]
      exact lt_of_le_of_lt (clipWeight_le_two (by rw [hs']; decide)) (by norm_num)
  refine ⟨Runs.jump (.error s 0 q hm contact) rfl, ?_, count, same⟩
  exact {
    quiet := ⟨inv.quiet.main,
      fun q' => by
        by_cases h : q' = q
        · subst q'; rw [hs']; decide
        · rw [other q' h]; exact inv.quiet.no_mark q',
      inv.quiet.raw⟩
    charge := inv.charge
    ready := fun q' hr => by
      by_cases h : q' = q
      · subst q'; rw [hs'] at hr; cases hr
      · rw [other q' h] at hr; exact inv.ready q' hr
    silent := fun q' hr => by
      by_cases h : q' = q
      · subst q'; rw [hs'] at hr; cases hr
      · rw [other q' h] at hr; exact inv.silent q' hr
    error := fun q' hr => by
      by_cases h : q' = q
      · subst q'
        show _ ≤ s.x 0 (.m q) ∧ s.x 0 (.m q) ≤ 1
        rw [contact]
        exact ⟨l₂.le, by linarith⟩
      · rw [other q' h] at hr; exact inv.error q' hr
    energy := inv.energy
    gain := inv.gain
    time := inv.time
    dates := fun q' hq' => by
      by_cases h : q' = q
      · subst q'
        rw [readyEq]
        exact inv.dates q (by rw [hm]; decide)
      · rw [readyOther q' h]
        exact inv.dates q' (by rw [← other q' h]; exact hq') }

theorem settle_jump_ready {θ ε level D} {s : Snapshot 1} {q : Port} (box : @PhysicalBox 1 θ ε)
    (config : BatchConfig θ level) (inv : Settling θ level D s) (hm : s.aux 0 q = .error)
    (due : sensorNext θ s q = s.time) :
    Runs θ s (setAux s 0 q .ready) 0 ∧ Settling θ level D (setAux s 0 q .ready) ∧
      settleCount θ (setAux s 0 q .ready) < settleCount θ s ∧
      SSame θ s (setAux s 0 q .ready) := by
  obtain ⟨l₁, l₂, l₃, l₄⟩ := levels_of_config config q
  have rates := box.rates_positive 0 q
  have zero : decayTime (s.x 0 (.m q)) ((θ 0).thresholds.auxReady q) ((θ 0).le q) = 0 := by
    rw [sensorNext_error hm] at due
    linarith
  have contact : s.x 0 (.m q) = (θ 0).thresholds.auxReady q :=
    decayTime_zero (by linarith [(inv.error q hm).1]) (by linarith) rates.2.2 zero
  have hs' := setAux_same s q .ready
  have other (q' : Port) (h : q' ≠ q) := setAux_other s .ready h
  have readyOther (q' : Port) (h : q' ≠ q) :
      sensorReady θ (setAux s 0 q .ready) q' = sensorReady θ s q' :=
    sensorReady_congr rfl rfl (other q' h)
  have same : SSame θ s (setAux s 0 q .ready) := by
    refine ⟨fun q' => ?_, rfl, rfl⟩
    unfold ctarget
    by_cases h : q' = q
    · subst q'
      rw [targetGain_ready hs', targetGain_error hm, contact, sub_self, mul_zero, add_zero]
      rfl
    · rw [targetGain_other .ready h]
  have count : settleCount θ (setAux s 0 q .ready) < settleCount θ s := by
    have zero' : clipWeight θ (setAux s 0 q .ready) q = 0 := by
      have nc : ¬ Clipping θ (setAux s 0 q .ready) q := fun h => by
        have := h.1.1; rw [hs'] at this; cases this
      simp [clipWeight, hs', nc]
    have pos : 0 < clipWeight θ s q := by
      unfold clipWeight
      simp only [hm, reduceCtorEq, ite_false, ite_true]
      split_ifs <;> omega
    refine settleCount_lt_of (q := q) (fun q' => ?_) (by rw [zero']; exact pos)
    by_cases h : q' = q
    · subst q'; rw [zero']; exact Nat.zero_le _
    · rw [clipWeight_other .ready h]
  refine ⟨Runs.jump (.auxReady s 0 q hm contact) rfl, ?_, count, same⟩
  exact {
    quiet := ⟨inv.quiet.main,
      fun q' => by
        by_cases h : q' = q
        · subst q'; rw [hs']; decide
        · rw [other q' h]; exact inv.quiet.no_mark q',
      inv.quiet.raw⟩
    charge := inv.charge
    ready := fun q' hr => by
      by_cases h : q' = q
      · subst q'
        show 1 / 200 ≤ s.x 0 (.m q) ∧ s.x 0 (.m q) ≤ 2 / 25
        rw [contact]
        exact ⟨l₁, by linarith⟩
      · rw [other q' h] at hr; exact inv.ready q' hr
    silent := fun q' hr => by
      by_cases h : q' = q
      · subst q'; rw [hs'] at hr; cases hr
      · rw [other q' h] at hr; exact inv.silent q' hr
    error := fun q' hr => by
      by_cases h : q' = q
      · subst q'; rw [hs'] at hr; cases hr
      · rw [other q' h] at hr; exact inv.error q' hr
    energy := inv.energy
    gain := inv.gain
    time := inv.time
    dates := fun q' hq' => by
      by_cases h : q' = q
      · subst q'; exact absurd hs' hq'
      · rw [readyOther q' h]
        exact inv.dates q' (by rw [← other q' h]; exact hq') }

/-! ## 4. Event induction and the final wait -/

theorem settle_final_wait {θ ε level D rest} {s : Snapshot 1} (_box : @PhysicalBox 1 θ ε)
    (config : BatchConfig θ level) (inv : Settling θ level D s)
    (allReady : ∀ q, s.aux 0 q = .ready) (recovery : 0 ≤ s.x 0 .b ∧ s.x 0 .b ≤ 11 / 10)
    (wait : D + 19 ≤ rest) (pend : ∀ d ∈ s.pending, rest ≤ d.due) :
    ∃ u, Runs θ s u 0 ∧ RestState θ u ∧ u.time = rest ∧ u.pending = s.pending ∧
      (∀ q, u.x 0 (.z q) = ctarget θ s q) ∧ u.x 0 .b = s.x 0 .b := by
  have lt : s.time < rest := by linarith [inv.time]
  have ready (i : Fin 1) : s.main i = .ready := by rw [Subsingleton.elim i 0]; exact inv.quiet.main
  have sensors (i : Fin 1) (q : Port) : s.aux i q = .ready := by
    rw [Subsingleton.elim i 0]; exact allReady q
  have noneRaw (i : Fin 1) (q : Port) : s.raw i q = none := by
    rw [Subsingleton.elim i 0]; exact inv.quiet.raw q
  let u := quietAt s rest
  let waitFlow : ParameterFlow θ s u := {
    toFlowDynamics := quietDynamics s lt ready sensors noneRaw pend
    guards := by
      intro t ht
      have ht₁ : s.time ≤ t := ht.1
      apply port_guards (config.port 0) (ready 0)
      · change relax (1 / 2) (1 / 10) (s.x 0 .q) s.time t < level
        have h := relax_mem_band (rate := 1 / 2) (target := 1 / 10) (by norm_num) ht₁
          ⟨inv.charge.1, le_rfl⟩ ⟨le_rfl, inv.charge.1⟩
        exact h.2.trans_lt inv.charge.2
      · intro q
        have h : relax (1 / 2) (1 / 40) (s.x 0 (.m q)) s.time t < 1 :=
          relax_lt_one ht₁ (by linarith [(inv.ready q (allReady q)).2])
        simp only [sensors 0 q]
        exact h }
  have longWait : Real.exp (-(1 / 2) * (rest - s.time)) ≤ 1 / 9500 :=
    (Real.exp_le_exp.mpr (by linarith [inv.time])).trans exp_neg_long_wait
  have pos := Real.exp_pos (-(1 / 2) * (rest - s.time))
  have uCharge : 1 / 10 ≤ u.x 0 .q ∧ u.x 0 .q ≤ 1 / 10 + 1 / 10000 := by
    change 1 / 10 ≤ relax (1 / 2) (1 / 10) (s.x 0 .q) s.time rest ∧
      relax (1 / 2) (1 / 10) (s.x 0 .q) s.time rest ≤ _
    have level21 := config.fire.2
    have h₁ := mul_nonneg (sub_nonneg.mpr inv.charge.1) pos.le
    have h₂ := mul_le_mul (show s.x 0 .q - 1 / 10 ≤ 19 / 20 by linarith [inv.charge.2])
      longWait pos.le (by norm_num)
    constructor <;> dsimp only [relax] <;> linarith
  have uSensors (q : Port) : RestBand (u.x 0 (.m q)) := by
    change RestBand (relax (1 / 2) (1 / 40) (s.x 0 (.m q)) s.time rest)
    obtain ⟨m₀, m₁⟩ := inv.ready q (allReady q)
    have hi := mul_le_mul (show s.x 0 (.m q) - 1 / 40 ≤ 11 / 200 by linarith) longWait pos.le
      (by norm_num)
    have lo := mul_le_mul (show 1 / 40 - s.x 0 (.m q) ≤ 11 / 200 by linarith) longWait pos.le
      (by norm_num)
    refine ⟨?_, ?_⟩ <;> dsimp only [relax] <;> linarith
  have uEnergy : 50 ≤ u.x 0 .energy ∧ u.x 0 .energy ≤ 100 := by
    change relax 10 100 (s.x 0 .energy) s.time rest ∈ Icc (50 : ℝ) 100
    exact relax_mem_band (by norm_num) lt.le inv.energy ⟨by norm_num, le_rfl⟩
  have uGain (q : Port) : u.x 0 (.z q) = ctarget θ s q := by
    unfold ctarget
    rw [targetGain_ready (allReady q), min_eq_left (inv.gain q)]
    rfl
  exact ⟨u, Runs.flow waitFlow,
    ⟨ready 0, sensors 0, noneRaw 0, uCharge, uSensors, recovery, uEnergy, inv.gain⟩,
    rfl, rfl, uGain, rfl⟩

/-- The date of the next event of a busy port: its clip if it clips,
otherwise its ERROR entry or exit. -/
noncomputable def eventDate (θ : Fin 1 → Parameters) (s : Snapshot 1) (q : Port) : ℝ :=
  if Clipping θ s q then clipNext θ s q else sensorNext θ s q

theorem eventDate_le {θ ε level D} {s : Snapshot 1} (box : @PhysicalBox 1 θ ε)
    (config : BatchConfig θ level) (inv : Settling θ level D s) (q : Port) :
    eventDate θ s q ≤ sensorNext θ s q := by
  unfold eventDate
  split_ifs with hc
  · exact (clip_dates box config inv hc).2.1
  · exact le_rfl

theorem settle_next_event {θ ε level D} {s : Snapshot 1} (box : @PhysicalBox 1 θ ε)
    (config : BatchConfig θ level) (inv : Settling θ level D s) {p : Port}
    (busy : s.aux 0 p ≠ .ready) :
    ∃ q, s.aux 0 q ≠ .ready ∧ s.time ≤ eventDate θ s q ∧ eventDate θ s q ≤ D ∧
      (∀ q', s.aux 0 q' ≠ .ready → eventDate θ s q ≤ sensorNext θ s q') ∧
      (∀ q', Clipping θ s q' → eventDate θ s q ≤ clipNext θ s q') := by
  let B := (Finset.univ : Finset Port).filter fun q => s.aux 0 q ≠ .ready
  have ne : B.Nonempty := ⟨p, by simp [B, busy]⟩
  obtain ⟨q, hq, least⟩ := Finset.exists_min_image B (eventDate θ s) ne
  have hq' : s.aux 0 q ≠ .ready := by simpa [B] using hq
  have d := settle_dates box config inv q hq'
  refine ⟨q, hq', ?_, (eventDate_le box config inv q).trans (d.2.trans (inv.dates q hq')),
    fun q' h' => (least q' (by simp [B, h'])).trans (eventDate_le box config inv q'),
    fun q' hc => ?_⟩
  · unfold eventDate
    split_ifs with hc
    · exact (clip_dates box config inv hc).1.le
    · exact d.1
  · have busy' : s.aux 0 q' ≠ .ready := by rw [hc.1.1]; decide
    have h := least q' (by simp [B, busy'])
    have e : eventDate θ s q' = clipNext θ s q' := by simp [eventDate, hc]
    rw [e] at h
    exact h

/-- **The multi-port write with clipping, as an execution.** ERROR
entries, exits and clips are taken in their time order. Each gain ends at
its clipped plan `min (planned gain) (log cap)`. -/
theorem settle_run_exists {θ ε level D rest} (box : @PhysicalBox 1 θ ε)
    (config : BatchConfig θ level) (wait : D + 19 ≤ rest) :
    ∀ (s : Snapshot 1), Settling θ level D s → (0 ≤ s.x 0 .b ∧ s.x 0 .b ≤ 11 / 10) →
      (∀ d ∈ s.pending, rest ≤ d.due) →
      ∃ u, Runs θ s u 0 ∧ RestState θ u ∧ u.time = rest ∧ u.pending = s.pending ∧
        (∀ q, u.x 0 (.z q) = ctarget θ s q) ∧ u.x 0 .b = s.x 0 .b := by
  intro s inv recovery pend
  generalize hn : settleCount θ s = n
  induction n using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases all : ∀ q, s.aux 0 q = .ready
    · exact settle_final_wait box config inv all recovery wait pend
    simp only [not_forall] at all
    obtain ⟨p, busy⟩ := all
    obtain ⟨q, hq, after, beforeD, sensorLe, clipLe⟩ := settle_next_event box config inv busy
    have pendτ : ∀ d ∈ s.pending, eventDate θ s q ≤ d.due := fun d hd => by
      linarith [pend d hd]
    -- one step: a flow (possibly empty) and possibly a jump, with fewer events
    obtain ⟨s₂, step, inv₂, less, same₂⟩ : ∃ s₂, Runs θ s s₂ 0 ∧ Settling θ level D s₂ ∧
        settleCount θ s₂ < settleCount θ s ∧ SSame θ s s₂ := by
      by_cases hc : Clipping θ s q
      · have date : eventDate θ s q = clipNext θ s q := by simp [eventDate, hc]
        have lt : s.time < eventDate θ s q := by
          rw [date]; exact (clip_dates box config inv hc).1
        obtain ⟨⟨flow⟩, inv₁, same⟩ := settle_advance box config inv lt beforeD sensorLe clipLe
          pendτ
        refine ⟨_, Runs.flow flow, inv₁, ?_, same⟩
        rw [date]
        exact settleCount_lt_of (q := q) (fun q' => flow_weight_le box inv _ q')
          (flow_weight_clip box config inv hc).1
      · have date : eventDate θ s q = sensorNext θ s q := by simp [eventDate, hc]
        obtain ⟨s₁, pre, inv₁, count₁, same₁, auxEq, due⟩ :
            ∃ s₁, Runs θ s s₁ 0 ∧ Settling θ level D s₁ ∧ settleCount θ s₁ ≤ settleCount θ s ∧
              SSame θ s s₁ ∧ s₁.aux 0 q = s.aux 0 q ∧ sensorNext θ s₁ q = s₁.time := by
          rcases after.eq_or_lt with now | later
          · exact ⟨s, Runs.nil s, inv, le_rfl, SSame.refl θ s, rfl, by rw [← date]; exact now.symm⟩
          · obtain ⟨⟨flow⟩, inv₁, same⟩ := settle_advance box config inv later beforeD sensorLe
              clipLe pendτ
            have dates := settle_advance_dates box config inv (eventDate θ s q)
            exact ⟨settleAt θ s (eventDate θ s q), Runs.flow flow, inv₁,
              settleCount_le_of (fun q' => flow_weight_le box inv _ q'), same, rfl,
              by rw [(dates q hq).1, date]; rfl⟩
        rcases hm : s₁.aux 0 q with _ | _ | _ | _
        · exact absurd (auxEq.symm.trans hm) hq
        · exact absurd hm (inv₁.quiet.no_mark q)
        · obtain ⟨jump, inv₂, less, same₂⟩ := settle_jump_error box config inv₁ hm due
          exact ⟨_, pre.append jump, inv₂, by omega, same₁.trans same₂⟩
        · obtain ⟨jump, inv₂, less, same₂⟩ := settle_jump_ready box config inv₁ hm due
          exact ⟨_, pre.append jump, inv₂, by omega, same₁.trans same₂⟩
    have recovery₂ : 0 ≤ s₂.x 0 .b ∧ s₂.x 0 .b ≤ 11 / 10 := by
      rw [same₂.recovery]; exact recovery
    have pend₂ : ∀ d ∈ s₂.pending, rest ≤ d.due := by rw [same₂.queue]; exact pend
    obtain ⟨u, run, rested, date, queue, gains, b⟩ :=
      ih (settleCount θ s₂) (by omega) s₂ inv₂ recovery₂ pend₂ rfl
    refine ⟨u, step.append run, rested, date, ?_, ?_, ?_⟩
    · rw [queue, same₂.queue]
    · intro q'
      rw [gains q', same₂.target q']
    · rw [b, same₂.recovery]

/-! ## 5. Obligation O3 and the full M1 target -/

/-- **Obligations O1 + O3 (`SettleWriteClipped`), discharged.** -/
theorem settle_write_clipped {θ ε level} (box : @PhysicalBox 1 θ ε)
    (config : BatchConfig θ level) : SettleWriteClipped θ level := by
  intro e L rest _nd inv main charge raw busy idle wait pend
  have inL (q : Port) (h : e.aux 0 q ≠ .ready) : q ∈ L := by
    by_contra hq
    exact h (idle q hq).1
  have silentDate (q : Port) (hq : q ∈ L) : sensorReady θ e q ≤ e.time + 1 := by
    obtain ⟨mode, _, S, h₁, h₂, value⟩ := busy q hq
    obtain ⟨l₁, l₂, l₃, l₄⟩ := levels_of_config config q
    have rp := (box.rates_positive 0 q).2.1
    rw [sensorReady_silent mode, sensorNext_silent mode, value,
      decayTime_shift (by norm_num) (by linarith) rp]
    have long := (low_entry_silent_duration box q ⟨l₃, l₄⟩).2
    have short := error_section_short box config q
    unfold decayTime at long ⊢
    unfold decayTime at short
    linarith
  have settling : Settling θ level (e.time + 1) e := {
    quiet := ⟨main, fun q => by
        by_cases hq : q ∈ L
        · rw [(busy q hq).1]; decide
        · rw [(idle q hq).1]; decide, raw⟩
    charge := charge
    ready := fun q hr => by
      have hq : q ∉ L := fun h => by rw [(busy q h).1] at hr; cases hr
      have band := (idle q hq).2
      exact ⟨by linarith [band.1], by linarith [band.2]⟩
    silent := fun q hs => by
      have hq := inL q (by rw [hs]; decide)
      obtain ⟨_, above, S, h₁, h₂, value⟩ := busy q hq
      refine ⟨above.le, ?_⟩
      rw [value]
      exact (decay_upper le_rfl (by norm_num) (box.rates_positive 0 q).2.1.le
        (by linarith)).trans (by norm_num)
    error := fun q he => by
      have hq := inL q (by rw [he]; decide)
      rw [(busy q hq).1] at he
      cases he
    energy := inv.reserve 0
    gain := inv.gain 0
    time := by linarith
    dates := fun q hq => silentDate q (inL q hq) }
  obtain ⟨u, run, rested, date, queue, gains, b⟩ :=
    settle_run_exists box config (show e.time + 1 + 19 ≤ rest by linarith) e settling
      (inv.recovery 0) pend
  refine ⟨u, run, rested, date, queue, fun q hq => ?_, fun q hq => ?_, b⟩
  · rw [gains q]; unfold ctarget; rw [targetGain_silent (busy q hq).1]
  · rw [gains q]; unfold ctarget
    rw [targetGain_ready (idle q hq).1, min_eq_left (inv.gain 0 q)]

/-- **The M1 target `native_batch_step`, with no open obligation.** Every
batch (empty, one, two or three ports) of a rested single cell, in either
fabrication box, ends at rest in exactly one branch: FIRE (one emission,
no gain and no recovery change) or silent (no emission, each batch gain
moved by one whole dose clipped at its cap, nothing else written). -/
theorem native_batch_step : NativeBatchStep :=
  native_batch_step_of_settleClipped settle_write_clipped

/-! ## 6. Uniqueness: every complete execution has the same outcome -/

/-- A rested cell whose queue is due strictly later has no move left. -/
theorem rest_complete {θ : Fin 1 → Parameters} {level : ℝ} {s u : Snapshot 1}
    (config : BatchConfig θ level) (e : ParameterExecution θ (fun _ _ => []) s u)
    (rested : RestState θ u) (due : ∀ d ∈ u.pending, u.time < d.due) :
    ParameterCompleteThrough e u.time := by
  refine ⟨rfl, ?_, due⟩
  apply u.no_parameter_jump
  · apply port_guards (config.port 0) rested.main
      (by linarith [rested.charge.2, config.fire.1])
    intro q
    simp only [rested.aux q]
    exact lt_of_le_of_lt (rested.sensors q).2 (by norm_num)
  · exact due
  · intro i q o h
    rw [Subsingleton.elim i 0, rested.raw q] at h
    cases h

theorem _root_.RecursiveLearning.Native.RestState.of_observational {θ : Fin 1 → Parameters} {u v : Snapshot 1}
    (h : u.ObservationalEq v) (r : RestState θ u) : RestState θ v := by
  have hx := h.values
  have hm := h.main
  have ha := h.aux
  have hr := h.raw
  refine ⟨?_, fun q => ?_, fun q => ?_, ?_, fun q => ?_, ?_, ?_, fun q => ?_⟩
  · rw [← hm]; exact r.main
  · rw [← ha]; exact r.aux q
  · rw [← hr]; exact r.raw q
  · rw [← hx]; exact r.charge
  · rw [← hx]; exact r.sensors q
  · rw [← hx]; exact r.recovery
  · rw [← hx]; exact r.energy
  · rw [← hx]; exact r.caps q

/-- **Uniqueness of the batch step.** If the deliveries after the batch
are due strictly after `rest`, then *every* execution from the batch
state that is complete through `rest` ends at rest in the branch given
by `BatchFires`, with the same gains, the same recovery rate, the same
queue and the same FIRE dates as the constructed one: in the FIRE branch
exactly one FIRE, at the first contact `tf` of the summed pulse response
with the FIRE level; in the silent branch none. -/
theorem native_batch_step_unique {θ ε level rest} {s : Snapshot 1} {L : List Port}
    {later : List (Delivery 1)}
    (box : @PhysicalBox 1 θ ε) (config : BatchConfig θ level) (state : RestState θ s)
    (recovery : 7 / 100 ≤ s.x 0 .b ∧ s.x 0 .b ≤ 1 / 10) (nd : L.Nodup)
    (queue : s.pending = batchQueue s.time L later) (wait : s.time + 24 ≤ rest)
    (laterDue : ∀ d ∈ later, rest < d.due)
    {v : Snapshot 1} (other : ParameterExecution θ (fun _ _ => []) s v)
    (complete : ParameterCompleteThrough other rest) :
    RestState θ v ∧ v.pending.Perm later ∧ v.x 0 .b = s.x 0 .b ∧
      ((BatchFires s L.toFinset level ∧
          (∃ tf, other.emissionTimes 0 = [tf] ∧ s.time + 17 / 360 < tf ∧ tf ≤ s.time + 1 ∧
            readyPulse (s.x 0 .q) (batchDrive s L.toFinset) s.time tf = level) ∧
          ∀ q, v.x 0 (.z q) = s.x 0 (.z q)) ∨
       (¬ BatchFires s L.toFinset level ∧ other.emissions = [] ∧
          (∀ q ∈ L, v.x 0 (.z q) = min (s.x 0 (.z q) + dose θ q) (Real.log ((θ 0).cap q))) ∧
          (∀ q ∉ L, v.x 0 (.z q) = s.x 0 (.z q)))) := by
  have bounds := cell_threshold_bounds config.cell config.fire
  have laterLe : ∀ d ∈ later, rest ≤ d.due := fun d hd => (laterDue d hd).le
  by_cases fires : BatchFires s L.toFinset level
  · obtain ⟨u, tf, ⟨e, he⟩, h₁, h₂, h₃, rested, date, pend, gains, b⟩ :=
      batch_fire_exists box config state recovery nd queue (by linarith) laterLe
        (early_quiet _ box state config.fire.1) fires
    have done : ParameterCompleteThrough e rest :=
      date ▸ rest_complete config e rested (fun d hd => by
        rw [pend] at hd; rw [date]; exact laterDue d hd)
    have obs := (ParameterExecution.observational_unique box bounds e other state.physical done
      complete).1
    have times := ParameterExecution.emissionTimes_unique e other box bounds state.physical done
      complete 0
    refine ⟨rested.of_observational obs, by rw [← pend]; exact obs.pending.symm,
      by rw [← obs.values]; exact b, Or.inl ⟨fires, ⟨tf, ?_, h₁, h₂, h₃⟩,
        fun q => by rw [← obs.values]; exact gains q⟩⟩
    rw [← times]
    simp [ParameterExecution.emissionTimes, he]
  · obtain ⟨u, n, ⟨e, he⟩, rested, date, pend, b, branch⟩ :=
      native_batch_step box config state recovery nd queue wait laterLe
    rcases branch with ⟨f, _⟩ | ⟨_, n0, inL, outL⟩
    · exact absurd f fires
    have done : ParameterCompleteThrough e rest :=
      date ▸ rest_complete config e rested (fun d hd => by
        rw [pend] at hd; rw [date]; exact laterDue d hd)
    have h := ParameterExecution.observational_unique box bounds e other state.physical done
      complete
    have obs := h.1
    have len : other.emissions.length = 0 := by rw [← h.2.length_eq, he, n0]
    refine ⟨rested.of_observational obs, by rw [← pend]; exact obs.pending.symm,
      by rw [← obs.values]; exact b, Or.inr ⟨fires, List.eq_nil_of_length_eq_zero len,
        fun q hq => ?_, fun q hq => ?_⟩⟩
    · rw [← obs.values]; exact inL q (List.mem_toFinset.mpr hq)
    · rw [← obs.values]; exact outL q (fun h => hq (List.mem_toFinset.mp h))

end RecursiveLearning.Native.Batch.Clip
