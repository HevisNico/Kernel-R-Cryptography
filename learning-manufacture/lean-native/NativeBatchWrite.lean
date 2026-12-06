import Training.NativeBatch

/-! # M1, obligation O1: the multi-port write after a silent batch pulse

After the pulse of a silent batch the main cell is READY with no input,
and up to three sensors are SILENT. Each goes SILENT → ERROR → READY on its
own clock; the ERROR sections may overlap. While a sensor is in ERROR its
gain integrates `8 · le · m`, which is eight times the sensor decrease, so
the whole section writes `8 (error − auxReady)` whatever the overlap.

Sections: 1 the explicit flow of this regime, for any set of SILENT, ERROR
and READY sensors (`settleValues`, `settleDynamics`); 2 the invariant
`Settling`, the conserved planned gains `targetGain`, and the advance to
the next event; 3 the ERROR entry and exit jumps; 4 event induction and the
final quiet wait (`settle_run_exists`); 5 obligation O1 (`settle_write`). -/

namespace RecursiveLearning.Native.Batch
open KernelR.Hybrid Set MeasureTheory RecursiveLearning.Native

/-! ## 1. The explicit flow -/

/-- The main cell is READY, no sensor is in MARK and there is no pulse. -/
structure Quiet (s : Snapshot 1) : Prop where
  main : s.main 0 = .ready
  no_mark : ∀ q, s.aux 0 q ≠ .mark
  raw : ∀ q, s.raw 0 q = none

/-- The gain of a sensor: it integrates eight times the sensor decrease
while in ERROR, and is constant otherwise. -/
noncomputable def settleGain (θ : Fin 1 → Parameters) (s : Snapshot 1) (q : Port) (t : ℝ) : ℝ :=
  if s.aux 0 q = .error then s.x 0 (.z q) + 8 * (s.x 0 (.m q) - refractorySensor θ s q t)
  else s.x 0 (.z q)

noncomputable def settleWork (θ : Fin 1 → Parameters) (s : Snapshot 1) (t : ℝ) : ℝ :=
  (∑ q : Port, if s.aux 0 q = .ready then 0 else sensorRate θ s q * refractorySensor θ s q t) +
  ∑ q : Port, if s.aux 0 q = .error then 8 * (θ 0).le q * refractorySensor θ s q t else 0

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
  | .z q => if s.aux 0 q = .error then 8 * (θ 0).le q * refractorySensor θ s q t else 0
  | .b => 0
  | .energy => 10 * (100 - settleEnergy θ s t) - settleWork θ s t

theorem sensorRate_error {θ : Fin 1 → Parameters} {s : Snapshot 1} {q : Port}
    (h : s.aux 0 q = .error) : sensorRate θ s q = (θ 0).le q := by
  simp [sensorRate, protectedReadyRate, h]

theorem sensorRate_silent {θ : Fin 1 → Parameters} {s : Snapshot 1} {q : Port}
    (h : s.aux 0 q = .silent) : sensorRate θ s q = (θ 0).ls q := by
  simp [sensorRate, protectedReadyRate, h]

theorem refractorySensor_derivative (θ : Fin 1 → Parameters) (s : Snapshot 1) (q : Port) (t : ℝ) :
    HasDerivAt (refractorySensor θ s q) (refractoryRhs θ s t (.m q)) t :=
  refractoryValues_derivative θ s t 0 (.m q)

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
    by_cases h : s.aux 0 q = .error
    · simp only [h, ite_true]; exact continuous_const.mul (sensor q)
    · simp only [h, ite_false]; fun_prop

theorem settleEnergy_derivative (θ : Fin 1 → Parameters) (s : Snapshot 1) (t : ℝ) :
    HasDerivAt (settleEnergy θ s) (10 * (100 - settleEnergy θ s t) - settleWork θ s t) t := by
  exact ((relax_derivative 10 100 (s.x 0 .energy) s.time t).sub
    (linearConvolution_derivative (settleWork_continuous θ s) 10 s.time t)).congr_deriv
      (by dsimp only [settleEnergy]; ring)

theorem settleGain_derivative (θ : Fin 1 → Parameters) (s : Snapshot 1) (q : Port) (t : ℝ) :
    HasDerivAt (settleGain θ s q) (settleRhs θ s t (.z q)) t := by
  by_cases h : s.aux 0 q = .error
  · have d := ((refractorySensor_derivative θ s q t).const_sub (s.x 0 (.m q))).const_mul 8
      |>.const_add (s.x 0 (.z q))
    have f : settleGain θ s q =
        fun v => s.x 0 (.z q) + 8 * (s.x 0 (.m q) - refractorySensor θ s q v) := by
      funext v; simp [settleGain, h]
    rw [f]
    convert d using 1
    simp [settleRhs, refractoryRhs, h, sensorRate_error h]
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
    by_cases h : s.aux 0 q = .error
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
    by_cases h : s.aux 0 q = .error <;> simp [settleValues, settleGain, h, sensor q]
  | b => rfl
  | energy => simp [settleValues, settleEnergy, relax_initial, linearConvolution_initial]

/-- With the ERROR gates open (energy positive, gain under the cap), the
kernel field is the explicit one. -/
theorem settle_field {θ : Fin 1 → Parameters} {s : Snapshot 1} (hs : Quiet s) {t : ℝ}
    (gate : ∀ q, s.aux 0 q = .error →
      0 < settleEnergy θ s t ∧ settleGain θ s q t < Real.log ((θ 0).cap q))
    (i : Fin 1) (c : Coord) :
    field θ s (settleValues θ s t) t i c = settleRhs θ s t c := by
  rw [Subsingleton.elim i 0]
  have current0 (q : Port) : current s 0 q t = 0 := by simp [current, hs.raw q]
  have noMark (q : Port) : markAct θ s (settleValues θ s t) 0 q = 0 := by
    simp [markAct, hs.main]
  have errorEq (q : Port) : errorAct θ s (settleValues θ s t) 0 q =
      if s.aux 0 q = .error then 8 * (θ 0).le q * refractorySensor θ s q t else 0 := by
    by_cases h : s.aux 0 q = .error
    · have g := gate q h
      have g' : 0 < settleValues θ s t 0 .energy ∧
          settleValues θ s t 0 (.z q) < Real.log ((θ 0).cap q) := g
      simp only [errorAct, h, hs.main, ite_true, g'.1, g'.2, and_self]
      rfl
    · simp [errorAct, h]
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
    (gate : ∀ t ∈ Ioo s.time T, ∀ q, s.aux 0 q = .error →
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

/-! ## 2. The invariant and the advance to the next event -/

/-- The gain a sensor will hold once it is READY again: its present gain
plus what its remaining ERROR section will write. -/
noncomputable def targetGain (θ : Fin 1 → Parameters) (s : Snapshot 1) (q : Port) : ℝ :=
  s.x 0 (.z q) + match s.aux 0 q with
    | .silent => dose θ q
    | .error => 8 * (s.x 0 (.m q) - (θ 0).thresholds.auxReady q)
    | _ => 0

theorem targetGain_ready {θ : Fin 1 → Parameters} {s : Snapshot 1} {q : Port}
    (h : s.aux 0 q = .ready) : targetGain θ s q = s.x 0 (.z q) := by
  simp [targetGain, h]

theorem targetGain_silent {θ : Fin 1 → Parameters} {s : Snapshot 1} {q : Port}
    (h : s.aux 0 q = .silent) : targetGain θ s q = s.x 0 (.z q) + dose θ q := by
  simp [targetGain, h]

theorem targetGain_error {θ : Fin 1 → Parameters} {s : Snapshot 1} {q : Port}
    (h : s.aux 0 q = .error) : targetGain θ s q =
      s.x 0 (.z q) + 8 * (s.x 0 (.m q) - (θ 0).thresholds.auxReady q) := by
  simp [targetGain, h]

/-- The write regime with every pending contact ahead and every busy
sensor READY again by `D`. -/
structure Settling (θ : Fin 1 → Parameters) (level D : ℝ) (s : Snapshot 1) : Prop where
  quiet : Quiet s
  charge : 1 / 10 ≤ s.x 0 .q ∧ s.x 0 .q < level
  ready : ∀ q, s.aux 0 q = .ready → 1 / 200 ≤ s.x 0 (.m q) ∧ s.x 0 (.m q) ≤ 2 / 25
  silent : ∀ q, s.aux 0 q = .silent →
    (θ 0).thresholds.error q ≤ s.x 0 (.m q) ∧ s.x 0 (.m q) ≤ 1
  error : ∀ q, s.aux 0 q = .error →
    (θ 0).thresholds.auxReady q ≤ s.x 0 (.m q) ∧ s.x 0 (.m q) ≤ 1
  energy : 50 ≤ s.x 0 .energy ∧ s.x 0 .energy ≤ 100
  target : ∀ q, targetGain θ s q ≤ Real.log ((θ 0).cap q)
  time : s.time ≤ D
  dates : ∀ q, s.aux 0 q ≠ .ready → sensorReady θ s q ≤ D

/-- Two states of the same write: same planned gains, recovery and queue. -/
structure SSame (θ : Fin 1 → Parameters) (s s' : Snapshot 1) : Prop where
  target : ∀ q, targetGain θ s' q = targetGain θ s q
  recovery : s'.x 0 .b = s.x 0 .b
  queue : s'.pending = s.pending

theorem SSame.refl (θ : Fin 1 → Parameters) (s : Snapshot 1) : SSame θ s s :=
  ⟨fun _ => rfl, rfl, rfl⟩

theorem SSame.trans {θ : Fin 1 → Parameters} {s s' s'' : Snapshot 1}
    (h : SSame θ s s') (k : SSame θ s' s'') : SSame θ s s'' :=
  ⟨fun q => (k.target q).trans (h.target q), k.recovery.trans h.recovery, k.queue.trans h.queue⟩

theorem levels_of_config {θ : Fin 1 → Parameters} {level : ℝ} (config : BatchConfig θ level)
    (q : Port) : 1 / 200 ≤ (θ 0).thresholds.auxReady q ∧
      (θ 0).thresholds.auxReady q < (θ 0).thresholds.error q ∧
      7 / 100 ≤ (θ 0).thresholds.error q ∧ (θ 0).thresholds.error q ≤ 2 / 25 :=
  ⟨(config.exit q).1, (config.exit q).2, (config.entry q).1, (config.entry q).2⟩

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

/-- A busy sensor stays in `[0, 1]` and its drain rate in `[0, 11]`. -/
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

/-- The energy reserve of the write regime: at most three busy sensors,
each draining at most `11 + 88` units. -/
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
    have term₂ (q : Port) : 0 ≤ (if s.aux 0 q = .error then
        8 * (θ 0).le q * refractorySensor θ s q v else 0) ∧
        (if s.aux 0 q = .error then 8 * (θ 0).le q * refractorySensor θ s q v else 0) ≤ 88 := by
      by_cases h : s.aux 0 q = .error
      · have busy : s.aux 0 q ≠ .ready := by rw [h]; decide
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

/-- A flow of the write regime keeps the planned gains and the event dates. -/
theorem settle_advance_same {θ ε level D} {s : Snapshot 1} (box : @PhysicalBox 1 θ ε)
    (config : BatchConfig θ level) (inv : Settling θ level D s) (τ : ℝ) :
    SSame θ s (settleAt θ s τ) ∧ ∀ q, s.aux 0 q ≠ .ready →
      sensorNext θ (settleAt θ s τ) q = sensorNext θ s q ∧
      sensorReady θ (settleAt θ s τ) q = sensorReady θ s q := by
  have ht : (settleAt θ s τ).time = τ := rfl
  refine ⟨⟨fun q => ?_, rfl, rfl⟩, fun q busy => ?_⟩
  · rcases hm : s.aux 0 q with _ | _ | _ | _
    · rw [targetGain_ready (s := settleAt θ s τ) hm, targetGain_ready hm]
      simp [settleAt, settleValues, settleGain, hm]
    · exact absurd hm (inv.quiet.no_mark q)
    · rw [targetGain_silent (s := settleAt θ s τ) hm, targetGain_silent hm]
      simp [settleAt, settleValues, settleGain, hm]
    · rw [targetGain_error (s := settleAt θ s τ) hm, targetGain_error hm]
      simp only [settleAt, settleValues, settleGain, hm, ite_true]
      ring
  · obtain ⟨l₁, l₂, _, _⟩ := levels_of_config config q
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

/-- The cell flows up to any date before its next ERROR entry or exit. -/
theorem settle_advance {θ ε level D} {s : Snapshot 1} {τ : ℝ} (box : @PhysicalBox 1 θ ε)
    (config : BatchConfig θ level) (inv : Settling θ level D s) (lt : s.time < τ)
    (before : τ ≤ D) (sensor : ∀ q, s.aux 0 q ≠ .ready → τ ≤ sensorNext θ s q)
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
  have qBand (t : ℝ) (ht : s.time ≤ t) :
      relax (1 / 2) (1 / 10) (s.x 0 .q) s.time t ∈ Icc (1 / 10) (s.x 0 .q) :=
    relax_mem_band (by norm_num) ht ⟨inv.charge.1, le_rfl⟩ ⟨le_rfl, inv.charge.1⟩
  have readyBand (q : Port) (hm : s.aux 0 q = .ready) (t : ℝ) (ht : s.time ≤ t) :
      relax (1 / 2) (1 / 40) (s.x 0 (.m q)) s.time t ∈ Icc (1 / 200) (2 / 25) :=
    relax_mem_band (by norm_num) ht (inv.ready q hm) ⟨by norm_num, by norm_num⟩
  have gate (t : ℝ) (ht : t ∈ Ioo s.time τ) (q : Port) (hm : s.aux 0 q = .error) :
      0 < settleEnergy θ s t ∧ settleGain θ s q t < Real.log ((θ 0).cap q) := by
    refine ⟨by linarith [(settle_reserve box config inv ht.1.le).1], ?_⟩
    obtain ⟨l₁, _, _, _⟩ := levels_of_config config q
    have above : (θ 0).thresholds.auxReady q < refractorySensor θ s q t := by
      have v : refractorySensor θ s q t =
          s.x 0 (.m q) * Real.exp (-(θ 0).le q * (t - s.time)) := by
        simp [refractorySensor, sensorRate, protectedReadyRate, hm]
      rw [v]
      exact decay_above (by linarith [(inv.error q hm).1]) (by linarith)
        (box.rates_positive 0 q).2.2 (by linarith [errorGap q hm, ht.2])
    have target := inv.target q
    rw [targetGain_error hm] at target
    simp only [settleGain, hm, ite_true]
    linarith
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
  obtain ⟨same, dates⟩ := settle_advance_same box config inv τ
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
    target := fun q => by rw [same.target q]; exact inv.target q
    time := before
    dates := fun q hq => by
      rw [(dates q hq).2]
      exact inv.dates q hq }

/-! ## 3. ERROR entry and exit -/

/-- The number of ERROR entries and exits still ahead. -/
def settleCount (s : Snapshot 1) : ℕ := ∑ q : Port, auxCount (s.aux 0 q)

theorem settleCount_lt {s : Snapshot 1} {q : Port} {mode : AuxMode}
    (h : auxCount mode < auxCount (s.aux 0 q)) : settleCount (setAux s 0 q mode) < settleCount s := by
  have le : ∀ q' ∈ (Finset.univ : Finset Port),
      auxCount ((setAux s 0 q mode).aux 0 q') ≤ auxCount (s.aux 0 q') := by
    intro q' _
    by_cases hq : q' = q
    · subst q'; rw [setAux_same]; exact h.le
    · rw [setAux_other s mode hq]
  exact Finset.sum_lt_sum le ⟨q, Finset.mem_univ q, by rw [setAux_same]; exact h⟩

theorem targetGain_other {θ : Fin 1 → Parameters} {s : Snapshot 1} {q q' : Port} (mode : AuxMode)
    (h : q' ≠ q) : targetGain θ (setAux s 0 q mode) q' = targetGain θ s q' := by
  unfold targetGain
  rw [setAux_other s mode h]
  rfl

/-- The ERROR entry of a SILENT sensor at its contact. -/
theorem settle_jump_error {θ ε level D} {s : Snapshot 1} {q : Port} (box : @PhysicalBox 1 θ ε)
    (config : BatchConfig θ level) (inv : Settling θ level D s) (hm : s.aux 0 q = .silent)
    (due : sensorNext θ s q = s.time) :
    Runs θ s (setAux s 0 q .error) 0 ∧ Settling θ level D (setAux s 0 q .error) ∧
      settleCount (setAux s 0 q .error) < settleCount s ∧ SSame θ s (setAux s 0 q .error) := by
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
    by_cases h : q' = q
    · subst q'
      rw [targetGain_error hs', targetGain_silent hm]
      show s.x 0 (.z q) + 8 * (s.x 0 (.m q) - _) = _
      rw [contact]
      rfl
    · exact targetGain_other .error h
  refine ⟨Runs.jump (.error s 0 q hm contact) rfl, ?_, settleCount_lt (by rw [hm]; decide), same⟩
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
    target := fun q' => by rw [same.target q']; exact inv.target q'
    time := inv.time
    dates := fun q' hq' => by
      by_cases h : q' = q
      · subst q'
        rw [readyEq]
        exact inv.dates q (by rw [hm]; decide)
      · rw [readyOther q' h]
        exact inv.dates q' (by rw [← other q' h]; exact hq') }

/-- The ERROR exit of a sensor at its contact. -/
theorem settle_jump_ready {θ ε level D} {s : Snapshot 1} {q : Port} (box : @PhysicalBox 1 θ ε)
    (config : BatchConfig θ level) (inv : Settling θ level D s) (hm : s.aux 0 q = .error)
    (due : sensorNext θ s q = s.time) :
    Runs θ s (setAux s 0 q .ready) 0 ∧ Settling θ level D (setAux s 0 q .ready) ∧
      settleCount (setAux s 0 q .ready) < settleCount s ∧ SSame θ s (setAux s 0 q .ready) := by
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
    by_cases h : q' = q
    · subst q'
      rw [targetGain_ready hs', targetGain_error hm, contact, sub_self, mul_zero, add_zero]
      rfl
    · exact targetGain_other .ready h
  refine ⟨Runs.jump (.auxReady s 0 q hm contact) rfl, ?_, settleCount_lt (by rw [hm]; decide),
    same⟩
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
    target := fun q' => by rw [same.target q']; exact inv.target q'
    time := inv.time
    dates := fun q' hq' => by
      by_cases h : q' = q
      · subst q'; exact absurd hs' hq'
      · rw [readyOther q' h]
        exact inv.dates q' (by rw [← other q' h]; exact hq') }

/-! ## 4. Event induction and the final wait -/

/-- Once every sensor is READY again, the cell waits quietly to rest. -/
theorem settle_final_wait {θ ε level D rest} {s : Snapshot 1} (_box : @PhysicalBox 1 θ ε)
    (config : BatchConfig θ level) (inv : Settling θ level D s)
    (allReady : ∀ q, s.aux 0 q = .ready) (recovery : 0 ≤ s.x 0 .b ∧ s.x 0 .b ≤ 11 / 10)
    (wait : D + 19 ≤ rest) (pend : ∀ d ∈ s.pending, rest ≤ d.due) :
    ∃ u, Runs θ s u 0 ∧ RestState θ u ∧ u.time = rest ∧ u.pending = s.pending ∧
      (∀ q, u.x 0 (.z q) = targetGain θ s q) ∧ u.x 0 .b = s.x 0 .b := by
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
  have uGain (q : Port) : u.x 0 (.z q) = targetGain θ s q := by
    rw [targetGain_ready (allReady q)]
    rfl
  have uCaps (q : Port) : u.x 0 (.z q) ≤ Real.log ((θ 0).cap q) := by
    rw [uGain q]; exact inv.target q
  exact ⟨u, Runs.flow waitFlow,
    ⟨ready 0, sensors 0, noneRaw 0, uCharge, uSensors, recovery, uEnergy, uCaps⟩,
    rfl, rfl, uGain, rfl⟩

/-- The earliest pending ERROR entry or exit, when some sensor is busy. -/
theorem settle_next_event {θ ε level D} {s : Snapshot 1} (box : @PhysicalBox 1 θ ε)
    (config : BatchConfig θ level) (inv : Settling θ level D s) {p : Port}
    (busy : s.aux 0 p ≠ .ready) :
    ∃ q, s.aux 0 q ≠ .ready ∧ s.time ≤ sensorNext θ s q ∧ sensorNext θ s q ≤ D ∧
      ∀ q', s.aux 0 q' ≠ .ready → sensorNext θ s q ≤ sensorNext θ s q' := by
  let B := (Finset.univ : Finset Port).filter fun q => s.aux 0 q ≠ .ready
  have ne : B.Nonempty := ⟨p, by simp [B, busy]⟩
  obtain ⟨q, hq, least⟩ := Finset.exists_min_image B (sensorNext θ s) ne
  have hq' : s.aux 0 q ≠ .ready := by simpa [B] using hq
  have d := settle_dates box config inv q hq'
  exact ⟨q, hq', d.1, d.2.trans (inv.dates q hq'),
    fun q' h' => least q' (by simp [B, h'])⟩

/-- **The multi-port write as an execution.** From any state of the write
regime, the cell takes its ERROR entries and exits in their time order,
whatever that order and however the ERROR sections overlap, and then waits
quietly to rest. Each gain ends at its planned value. -/
theorem settle_run_exists {θ ε level D rest} (box : @PhysicalBox 1 θ ε)
    (config : BatchConfig θ level) (wait : D + 19 ≤ rest) :
    ∀ (s : Snapshot 1), Settling θ level D s → (0 ≤ s.x 0 .b ∧ s.x 0 .b ≤ 11 / 10) →
      (∀ d ∈ s.pending, rest ≤ d.due) →
      ∃ u, Runs θ s u 0 ∧ RestState θ u ∧ u.time = rest ∧ u.pending = s.pending ∧
        (∀ q, u.x 0 (.z q) = targetGain θ s q) ∧ u.x 0 .b = s.x 0 .b := by
  intro s inv recovery pend
  generalize hn : settleCount s = n
  induction n using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases all : ∀ q, s.aux 0 q = .ready
    · exact settle_final_wait box config inv all recovery wait pend
    simp only [not_forall] at all
    obtain ⟨p, busy⟩ := all
    obtain ⟨q, hq, after, beforeD, least⟩ := settle_next_event box config inv busy
    obtain ⟨s₁, pre, inv₁, count₁, same₁, auxEq, due⟩ :
        ∃ s₁, Runs θ s s₁ 0 ∧ Settling θ level D s₁ ∧ settleCount s₁ = settleCount s ∧
          SSame θ s s₁ ∧ s₁.aux 0 q = s.aux 0 q ∧ sensorNext θ s₁ q = s₁.time := by
      rcases after.eq_or_lt with now | later
      · exact ⟨s, Runs.nil s, inv, rfl, SSame.refl θ s, rfl, now.symm⟩
      · obtain ⟨⟨flow⟩, inv₁, same⟩ := settle_advance box config inv later beforeD least
          (fun d hd => by linarith [pend d hd])
        obtain ⟨_, dates⟩ := settle_advance_same box config inv (sensorNext θ s q)
        exact ⟨settleAt θ s (sensorNext θ s q), Runs.flow flow, inv₁, rfl, same, rfl,
          (dates q hq).1⟩
    have recovery₁ : 0 ≤ s₁.x 0 .b ∧ s₁.x 0 .b ≤ 11 / 10 := by rw [same₁.recovery]; exact recovery
    have pend₁ : ∀ d ∈ s₁.pending, rest ≤ d.due := by rw [same₁.queue]; exact pend
    obtain ⟨s₂, jump, inv₂, less, same₂⟩ : ∃ s₂, Runs θ s₁ s₂ 0 ∧ Settling θ level D s₂ ∧
        settleCount s₂ < settleCount s₁ ∧ SSame θ s₁ s₂ := by
      rcases hm : s₁.aux 0 q with _ | _ | _ | _
      · exact absurd (auxEq.symm.trans hm) hq
      · exact absurd hm (inv₁.quiet.no_mark q)
      · exact ⟨_, settle_jump_error box config inv₁ hm due⟩
      · exact ⟨_, settle_jump_ready box config inv₁ hm due⟩
    have recovery₂ : 0 ≤ s₂.x 0 .b ∧ s₂.x 0 .b ≤ 11 / 10 := by
      rw [same₂.recovery]; exact recovery₁
    have pend₂ : ∀ d ∈ s₂.pending, rest ≤ d.due := by rw [same₂.queue]; exact pend₁
    obtain ⟨u, run, rested, date, queue, gains, b⟩ :=
      ih (settleCount s₂) (by omega) s₂ inv₂ recovery₂ pend₂ rfl
    refine ⟨u, pre.append (jump.append run), rested, date, ?_, ?_, ?_⟩
    · rw [queue, same₂.queue, same₁.queue]
    · intro q'
      rw [gains q', same₂.target q', same₁.target q']
    · rw [b, same₂.recovery, same₁.recovery]

/-! ## 5. Obligation O1 -/

/-- An ERROR section lasts less than `3/8`. -/
theorem error_section_short {θ ε level} (box : @PhysicalBox 1 θ ε) (config : BatchConfig θ level)
    (q : Port) :
    decayTime ((θ 0).thresholds.error q) ((θ 0).thresholds.auxReady q) ((θ 0).le q) < 3 / 8 := by
  obtain ⟨l₁, l₂, l₃, l₄⟩ := levels_of_config config q
  have rpos := (box.rates_positive 0 q).2.2
  have param := ((box.2 0 q).2.2.2.1).1
  change a / (3 / 20) * (1 - ε) ≤ (θ 0).le q at param
  have rlower : (8 : ℝ) ≤ (θ 0).le q := by
    have bound := mul_le_mul (show (4 / 3 : ℝ) / (3 / 20) ≤ a / (3 / 20) by
      dsimp [a]; linarith [KernelR.log_four_bounds.1]) (show (9 / 10 : ℝ) ≤ 1 - ε by
        linarith [box.epsilon_bounds.2]) (by norm_num) (by linarith [a_coarse_bounds.1])
    norm_num at bound
    exact bound.trans param
  have lowerPos : 0 < (θ 0).thresholds.auxReady q := by linarith
  have ratio : 1 < (θ 0).thresholds.error q / (θ 0).thresholds.auxReady q :=
    (lt_div_iff₀ lowerPos).2 (by linarith)
  have rat : (θ 0).thresholds.error q / (θ 0).thresholds.auxReady q ≤ 16 :=
    (div_le_iff₀ lowerPos).2 (by linarith)
  have series := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num) 8
  norm_num [Finset.sum_range_succ] at series
  have expBound : (16 : ℝ) < Real.exp 3 := by linarith
  have logBound := (Real.log_lt_iff_lt_exp (zero_lt_one.trans ratio)).2 (rat.trans_lt expBound)
  unfold decayTime
  exact (div_lt_iff₀ rpos).2 (by linarith)

/-- **O1, in the strong form: the write may land exactly on the cap.**
From the end of a silent batch pulse, the cell reaches rest at `rest`
without firing; each batch gain moves by one whole dose, every other gain
and the recovery rate stay put. The only room needed is
`z_q + dose_q ≤ log cap_q`. -/
theorem settle_write_at_cap {θ ε level} (box : @PhysicalBox 1 θ ε) (config : BatchConfig θ level)
    (e : Snapshot 1) (L : List Port) (rest : ℝ) (_nd : L.Nodup)
    (inv : ParameterPhysicalInvariant θ e) (main : e.main 0 = .ready)
    (charge : 1 / 10 ≤ e.x 0 .q ∧ e.x 0 .q < level) (raw : ∀ q, e.raw 0 q = none)
    (busy : ∀ q ∈ L, e.aux 0 q = .silent ∧ (θ 0).thresholds.error q < e.x 0 (.m q) ∧
      ∃ S, e.time - 1 ≤ S ∧ S < e.time - 1 + 1 / 20 ∧
        e.x 0 (.m q) = (4 / 5) * Real.exp (-(θ 0).ls q * (e.time - S)))
    (idle : ∀ q ∉ L, e.aux 0 q = .ready ∧ RestBand (e.x 0 (.m q)))
    (room : ∀ q ∈ L, e.x 0 (.z q) + dose θ q ≤ Real.log ((θ 0).cap q))
    (wait : e.time + 21 ≤ rest) (pend : ∀ d ∈ e.pending, rest ≤ d.due) :
    ∃ u, Runs θ e u 0 ∧ RestState θ u ∧ u.time = rest ∧ u.pending = e.pending ∧
      (∀ q ∈ L, u.x 0 (.z q) = e.x 0 (.z q) + dose θ q) ∧
      (∀ q ∉ L, u.x 0 (.z q) = e.x 0 (.z q)) ∧ u.x 0 .b = e.x 0 .b := by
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
    target := fun q => by
      by_cases hq : q ∈ L
      · rw [targetGain_silent (busy q hq).1]; exact room q hq
      · rw [targetGain_ready (idle q hq).1]; exact inv.gain 0 q
    time := by linarith
    dates := fun q hq => silentDate q (inL q hq) }
  obtain ⟨u, run, rested, date, queue, gains, b⟩ :=
    settle_run_exists box config (show e.time + 1 + 19 ≤ rest by linarith) e settling
      (inv.recovery 0) pend
  refine ⟨u, run, rested, date, queue, fun q hq => ?_, fun q hq => ?_, b⟩
  · rw [gains q, targetGain_silent (busy q hq).1]
  · rw [gains q, targetGain_ready (idle q hq).1]

/-- **Obligation O1 (`SettleWrite`), discharged.** -/
theorem settle_write {θ ε level} (box : @PhysicalBox 1 θ ε) (config : BatchConfig θ level) :
    SettleWrite θ level := by
  intro e L rest nd inv main charge raw busy idle room wait pend
  refine settle_write_at_cap box config e L rest nd inv main charge raw busy idle
    (fun q hq => ?_) wait pend
  have h := min_dose_of_room box (room q hq)
  rw [← h]
  exact min_le_right _ _

/-- The clipped write (O1 + O3) in every case where the clip is not
active: `z_q + dose_q ≤ log cap_q` for every port of the batch. -/
theorem settle_write_clipped_of_room {θ ε level} (box : @PhysicalBox 1 θ ε)
    (config : BatchConfig θ level) (e : Snapshot 1) (L : List Port) (rest : ℝ) (nd : L.Nodup)
    (inv : ParameterPhysicalInvariant θ e) (main : e.main 0 = .ready)
    (charge : 1 / 10 ≤ e.x 0 .q ∧ e.x 0 .q < level) (raw : ∀ q, e.raw 0 q = none)
    (busy : ∀ q ∈ L, e.aux 0 q = .silent ∧ (θ 0).thresholds.error q < e.x 0 (.m q) ∧
      ∃ S, e.time - 1 ≤ S ∧ S < e.time - 1 + 1 / 20 ∧
        e.x 0 (.m q) = (4 / 5) * Real.exp (-(θ 0).ls q * (e.time - S)))
    (idle : ∀ q ∉ L, e.aux 0 q = .ready ∧ RestBand (e.x 0 (.m q)))
    (room : ∀ q ∈ L, e.x 0 (.z q) + dose θ q ≤ Real.log ((θ 0).cap q))
    (wait : e.time + 21 ≤ rest) (pend : ∀ d ∈ e.pending, rest ≤ d.due) :
    ∃ u, Runs θ e u 0 ∧ RestState θ u ∧ u.time = rest ∧ u.pending = e.pending ∧
      (∀ q ∈ L, u.x 0 (.z q) = min (e.x 0 (.z q) + dose θ q) (Real.log ((θ 0).cap q))) ∧
      (∀ q ∉ L, u.x 0 (.z q) = e.x 0 (.z q)) ∧ u.x 0 .b = e.x 0 .b := by
  obtain ⟨u, run, rested, date, queue, inL, outL, b⟩ :=
    settle_write_at_cap box config e L rest nd inv main charge raw busy idle room wait pend
  exact ⟨u, run, rested, date, queue, fun q hq => by rw [inL q hq, min_eq_left (room q hq)],
    outL, b⟩

/-- **`native_batch_step` without O1**: every batch (empty, one, two or
three ports) of a rested cell, in either fabrication box, ends at rest in
exactly one of the two branches, provided the silent write does not cross
the cap (`z_q + dose_q ≤ log cap_q`; it may land on it). The remaining
case, a write that is clipped by the cap, is obligation O3. -/
theorem native_batch_step_unclipped {θ ε level rest} {s : Snapshot 1} {L : List Port}
    {later : List (Delivery 1)}
    (box : @PhysicalBox 1 θ ε) (config : BatchConfig θ level) (state : RestState θ s)
    (recovery : 7 / 100 ≤ s.x 0 .b ∧ s.x 0 .b ≤ 1 / 10) (nd : L.Nodup)
    (queue : s.pending = batchQueue s.time L later) (wait : s.time + 24 ≤ rest)
    (laterDue : ∀ d ∈ later, rest ≤ d.due)
    (room : ∀ q ∈ L, s.x 0 (.z q) + dose θ q ≤ Real.log ((θ 0).cap q)) :
    BatchOutcome θ level s L.toFinset later rest := by
  by_cases fires : BatchFires s L.toFinset level
  · exact native_batch_step_fire_all box config state recovery nd queue (by linarith) laterDue
      fires
  · have silent : ∀ t ∈ Icc s.time (s.time + 1),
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
      settle_write_at_cap box config e L rest nd inv main
        ⟨by rw [charge]; exact pulseLow, by rw [charge]; exact silent _ ⟨by linarith, le_rfl⟩⟩
        raw
        (fun q hq => by
          obtain ⟨mode, above, S, h₁, h₂, value⟩ := busy q hq
          exact ⟨mode, above, S, by rw [date]; linarith, by rw [date]; linarith, value⟩)
        idle (fun q hq => by rw [gains q]; exact room q hq) (by rw [date]; linarith)
        (by rw [pend]; exact laterDue)
    refine ⟨u, 0, run.append write, rested, uDate, by rw [uPend, pend], by rw [ub, b],
      Or.inr ⟨fires, rfl, ?_, ?_⟩⟩
    · intro q hq
      have hq' : q ∈ L := List.mem_toFinset.mp hq
      rw [inL q hq', gains q, min_eq_left (room q hq')]
    · intro q hq
      have hq' : q ∉ L := fun h => hq (List.mem_toFinset.mpr h)
      rw [outL q hq', gains q]

end RecursiveLearning.Native.Batch
