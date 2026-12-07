import M4.Cell

/-! # M4, skewed FIRE: the general explicit flow of one cell

One explicit flow for every mode of the single cell, provided that no sensor is in ERROR while
the main cell is READY (`Tame`). The main charge follows the live pulses (READY), decays at
rate `a` (FAST) or at the recovery rate (SLOW); every sensor follows its own pulse or its own
decay (`drivenSensor`); a MARK section during FAST or SLOW raises the recovery rate (protected
MARK), and the SLOW charge then decays at the moving recovery rate. -/

namespace RecursiveLearning.Native.M4.Skew
open KernelR.Hybrid Set MeasureTheory RecursiveLearning.Native

/-- No sensor is in ERROR while the main cell is READY. -/
def Tame (s : Snapshot 1) : Prop := s.main 0 = .ready → ∀ q, s.aux 0 q ≠ .error

/-- A sensor in MARK while the main cell is not READY. -/
def Prot (s : Snapshot 1) (q : Port) : Prop := s.aux 0 q = .mark ∧ s.main 0 ≠ .ready

noncomputable instance (s : Snapshot 1) (q : Port) : Decidable (Prot s q) := Classical.dec _

/-- A protected MARK section that still raises the recovery: the recovery is below its cap
`11/10` at the start of the flow (M5: the cap gate `1[b < 11/10]` of CELL.md). -/
def ProtB (s : Snapshot 1) (q : Port) : Prop := s.x 0 .b < 11 / 10 ∧ Prot s q

noncomputable instance (s : Snapshot 1) (q : Port) : Decidable (ProtB s q) := Classical.dec _

noncomputable def genB (θ : Fin 1 → Parameters) (s : Snapshot 1) (t : ℝ) : ℝ :=
  s.x 0 .b + ∑ q : Port, if ProtB s q then (1 / 2) * (s.x 0 (.m q) - drivenSensor θ s q t) else 0

noncomputable def genBRate (θ : Fin 1 → Parameters) (s : Snapshot 1) (t : ℝ) : ℝ :=
  ∑ q : Port, if ProtB s q then (1 / 2) * (θ 0).lm q * drivenSensor θ s q t else 0

noncomputable def genCharge (θ : Fin 1 → Parameters) (s : Snapshot 1) (t : ℝ) : ℝ :=
  match s.main 0 with
  | .ready => readyPulse (s.x 0 .q) (drivenAmplitude s) s.time t
  | .fast => s.x 0 .q * Real.exp (-a * (t - s.time))
  | .slow => s.x 0 .q * Real.exp (-∫ v in s.time..t, genB θ s v)

noncomputable def genMain (θ : Fin 1 → Parameters) (s : Snapshot 1) (t : ℝ) : ℝ :=
  match s.main 0 with
    | .ready => drivenAmplitude s * a * Real.exp (-a * (t - s.time))
    | .fast => a * genCharge θ s t
    | .slow => 11 / 10

noncomputable def genWork (θ : Fin 1 → Parameters) (s : Snapshot 1) (t : ℝ) : ℝ :=
  genMain θ s t +
  (∑ q : Port, if s.aux 0 q = .ready then
      (θ 0).inputGain q * (rawScale s q * a * Real.exp (-a * (t - s.time)))
    else sensorRate θ s q * drivenSensor θ s q t) + genBRate θ s t

noncomputable def genEnergy (θ : Fin 1 → Parameters) (s : Snapshot 1) (t : ℝ) : ℝ :=
  relax 10 100 (s.x 0 .energy) s.time t - linearConvolution 10 (genWork θ s) s.time t

noncomputable def genValues (θ : Fin 1 → Parameters) (s : Snapshot 1) (t : ℝ) : Values 1 :=
  fun _ c => match c with
  | .q => genCharge θ s t
  | .m q => drivenSensor θ s q t
  | .z q => s.x 0 (.z q)
  | .b => genB θ s t
  | .energy => genEnergy θ s t

noncomputable def genAt (θ : Fin 1 → Parameters) (s : Snapshot 1) (T : ℝ) : Snapshot 1 :=
  {s with time := T, x := genValues θ s T}

noncomputable def genRhs (θ : Fin 1 → Parameters) (s : Snapshot 1) (t : ℝ) : Coord → ℝ
  | .q => match s.main 0 with
    | .ready => (1 / 2) * (1 / 10 - genCharge θ s t) +
        drivenAmplitude s * a * Real.exp (-a * (t - s.time))
    | .fast => -a * genCharge θ s t
    | .slow => -genB θ s t * genCharge θ s t
  | .m q => drivenRhs θ s t (.m q)
  | .z _ => 0
  | .b => genBRate θ s t
  | .energy => 10 * (100 - genEnergy θ s t) - genWork θ s t

theorem genB_continuous (θ : Fin 1 → Parameters) (s : Snapshot 1) : Continuous (genB θ s) := by
  unfold genB
  apply continuous_const.add
  apply continuous_finsetSum
  intro q _
  by_cases h : ProtB s q
  · simp only [h, ite_true]
    exact continuous_const.mul (continuous_const.sub (drivenSensor_continuous θ s q))
  · simp only [h, ite_false]; exact continuous_const

theorem genBRate_continuous (θ : Fin 1 → Parameters) (s : Snapshot 1) :
    Continuous (genBRate θ s) := by
  unfold genBRate
  apply continuous_finsetSum
  intro q _
  by_cases h : ProtB s q
  · simp only [h, ite_true]
    exact continuous_const.mul (drivenSensor_continuous θ s q)
  · simp only [h, ite_false]; exact continuous_const

theorem genB_derivative (θ : Fin 1 → Parameters) (s : Snapshot 1) (t : ℝ) :
    HasDerivAt (genB θ s) (genBRate θ s t) t := by
  unfold genB genBRate
  have h : HasDerivAt (fun v => ∑ q : Port,
      (if ProtB s q then (1 / 2) * (s.x 0 (.m q) - drivenSensor θ s q v) else 0))
      (∑ q : Port, if ProtB s q then (1 / 2) * (θ 0).lm q * drivenSensor θ s q t else 0) t := by
    apply HasDerivAt.fun_sum
    intro q _
    by_cases hp : ProtB s q
    · simp only [hp, ite_true]
      have d := ((drivenSensor_derivative θ s q t).const_sub (s.x 0 (.m q))).const_mul (1 / 2)
      convert d using 1
      simp [drivenRhs, sensorRate, protectedReadyRate, hp.2.1]
      ring
    · simp only [hp, ite_false]; exact hasDerivAt_const t 0
  simpa using h.const_add (s.x 0 .b)

theorem genBInt_derivative (θ : Fin 1 → Parameters) (s : Snapshot 1) (t : ℝ) :
    HasDerivAt (fun u => ∫ v in s.time..u, genB θ s v) (genB θ s t) t :=
  ((genB_continuous θ s).integral_hasStrictDerivAt s.time t).hasDerivAt

theorem genCharge_derivative (θ : Fin 1 → Parameters) (s : Snapshot 1) (t : ℝ) :
    HasDerivAt (genCharge θ s) (genRhs θ s t .q) t := by
  rcases hm : s.main 0 with _ | _ | _
  · have f : genCharge θ s = readyPulse (s.x 0 .q) (drivenAmplitude s) s.time := by
      funext v; simp [genCharge, hm]
    rw [f]
    simpa [genRhs, hm, genCharge] using readyPulse_derivative (s.x 0 .q) (drivenAmplitude s) s.time t
  · have f : genCharge θ s = fun v => s.x 0 .q * Real.exp (-a * (id v - s.time)) := by
      funext v; simp [genCharge, hm]
    rw [f]
    have h := ((((hasDerivAt_id t).sub_const s.time).const_mul (-a)).exp).const_mul (s.x 0 .q)
    convert h using 1
    simp only [genRhs, hm, genCharge, id_eq]
    ring
  · have f : genCharge θ s = fun v => s.x 0 .q * Real.exp (-∫ w in s.time..v, genB θ s w) := by
      funext v; simp [genCharge, hm]
    rw [f]
    have h := ((genBInt_derivative θ s t).neg.exp).const_mul (s.x 0 .q)
    convert h using 1
    simp only [genRhs, hm, genCharge, Pi.neg_apply]
    ring

theorem genCharge_continuous (θ : Fin 1 → Parameters) (s : Snapshot 1) :
    Continuous (genCharge θ s) :=
  continuous_iff_continuousAt.mpr fun t => (genCharge_derivative θ s t).continuousAt

theorem genWork_continuous (θ : Fin 1 → Parameters) (s : Snapshot 1) :
    Continuous (genWork θ s) := by
  unfold genWork
  refine Continuous.add (Continuous.add ?_ ?_) (genBRate_continuous θ s)
  · unfold genMain
    rcases hm : s.main 0 with _ | _ | _
    · simp only; fun_prop
    · simp only; exact continuous_const.mul (genCharge_continuous θ s)
    · simp only; exact continuous_const
  · apply continuous_finsetSum
    intro q _
    by_cases h : s.aux 0 q = .ready
    · simp only [h, ite_true]; fun_prop
    · simp only [h, ite_false]
      exact continuous_const.mul (drivenSensor_continuous θ s q)

theorem genEnergy_derivative (θ : Fin 1 → Parameters) (s : Snapshot 1) (t : ℝ) :
    HasDerivAt (genEnergy θ s) (10 * (100 - genEnergy θ s t) - genWork θ s t) t := by
  exact ((relax_derivative 10 100 (s.x 0 .energy) s.time t).sub
    (linearConvolution_derivative (genWork_continuous θ s) 10 s.time t)).congr_deriv
      (by dsimp only [genEnergy]; ring)

theorem genValues_derivative (θ : Fin 1 → Parameters) (s : Snapshot 1) (t : ℝ)
    (i : Fin 1) (c : Coord) :
    HasDerivAt (fun v => genValues θ s v i c) (genRhs θ s t c) t := by
  cases c with
  | q => exact genCharge_derivative θ s t
  | m q => exact drivenSensor_derivative θ s q t
  | z q => exact hasDerivAt_const t (s.x 0 (.z q))
  | b => exact genB_derivative θ s t
  | energy => exact genEnergy_derivative θ s t

theorem genRhs_continuous (θ : Fin 1 → Parameters) (s : Snapshot 1) (c : Coord) :
    Continuous (fun t => genRhs θ s t c) := by
  have energy : Continuous (genEnergy θ s) :=
    continuous_iff_continuousAt.mpr fun t => (genEnergy_derivative θ s t).continuousAt
  have charge := genCharge_continuous θ s
  cases c with
  | q =>
    rcases hm : s.main 0 with _ | _ | _
    · simp only [genRhs, hm]
      exact (continuous_const.mul (continuous_const.sub charge)).add (by fun_prop)
    · simp only [genRhs, hm]; exact continuous_const.mul charge
    · simp only [genRhs, hm]; exact (genB_continuous θ s).neg.mul charge
  | m q => exact drivenRhs_continuous θ s (.m q)
  | z q => simp only [genRhs]; fun_prop
  | b => exact genBRate_continuous θ s
  | energy =>
    simp only [genRhs]
    exact (continuous_const.mul (continuous_const.sub energy)).sub (genWork_continuous θ s)

theorem genValues_initial (θ : Fin 1 → Parameters) (s : Snapshot 1) :
    genValues θ s s.time = s.x := by
  funext j c
  rw [Subsingleton.elim j 0]
  cases c with
  | q =>
    rcases hm : s.main 0 with _ | _ | _ <;> simp [genValues, genCharge, hm, readyPulse_initial]
  | m q => exact drivenSensor_initial θ s q
  | z q => rfl
  | b => simp [genValues, genB, drivenSensor_initial]
  | energy => simp [genValues, genEnergy, relax_initial, linearConvolution_initial]

/-- The gate of the protected MARK sections: energy and recovery headroom (only while the
recovery is below its cap; at the cap the MARK sections no longer act). -/
def Gate (θ : Fin 1 → Parameters) (s : Snapshot 1) (t : ℝ) : Prop :=
  (∃ q, ProtB s q) → 0 < genEnergy θ s t ∧ genB θ s t < 11 / 10

theorem genB_capped {θ : Fin 1 → Parameters} {s : Snapshot 1} (h : ¬ s.x 0 .b < 11 / 10)
    (t : ℝ) : genB θ s t = s.x 0 .b := by
  unfold genB
  rw [Finset.sum_eq_zero fun q _ => by simp [ProtB, h]]
  ring

theorem gen_markAct {θ : Fin 1 → Parameters} {s : Snapshot 1} {t : ℝ} (gate : Gate θ s t)
    (q : Port) : markAct θ s (genValues θ s t) 0 q =
      if ProtB s q then (1 / 2) * (θ 0).lm q * drivenSensor θ s q t else 0 := by
  unfold markAct
  by_cases hp : ProtB s q
  · obtain ⟨e, b⟩ := gate ⟨q, hp⟩
    simp only [hp, ite_true]
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hp.2.1, hp.2.2, e, b⟩)]
    rfl
  · simp only [hp, ite_false]
    by_cases hb : s.x 0 .b < 11 / 10
    · have hn : ¬ Prot s q := fun h => hp ⟨hb, h⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hn ⟨h.1, h.2.1⟩)]
    · have e : genValues θ s t 0 .b = s.x 0 .b := genB_capped hb t
      rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hb (by rw [← e]; exact h.2.2.2))]

/-- The kernel field is the explicit one. -/
theorem gen_field {θ : Fin 1 → Parameters} {s : Snapshot 1} (hs : Tame s) {t : ℝ}
    (live : ∀ q o, s.raw 0 q = some o → o ≤ t ∧ t < o + 1) (gate : Gate θ s t)
    (i : Fin 1) (c : Coord) :
    field θ s (genValues θ s t) t i c = genRhs θ s t c := by
  rw [Subsingleton.elim i 0]
  have cur (q : Port) := driven_current (s := s) (t := t) (live q)
  have noError (q : Port) : errorAct θ s (genValues θ s t) 0 q = 0 := by
    unfold errorAct
    by_cases hm : s.main 0 = .ready
    · simp [hs hm q]
    · simp [hm]
  have markEq (q : Port) := gen_markAct (θ := θ) (s := s) gate q
  have markSum : ∑ q : Port, markAct θ s (genValues θ s t) 0 q = genBRate θ s t := by
    unfold genBRate; exact Finset.sum_congr rfl fun q _ => markEq q
  have driveEq : drive s (genValues θ s t) 0 t =
      drivenAmplitude s * a * Real.exp (-a * (t - s.time)) := by
    simp only [drive, cur, genValues, drivenAmplitude, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q _
    ring
  have drain (q : Port) :
      (if s.aux 0 q = .ready then (θ 0).inputGain q * current s 0 q t
        else auxDrain (θ 0) (s.aux 0 q) q (genValues θ s t 0 (.m q))) =
      if s.aux 0 q = .ready then
        (θ 0).inputGain q * (rawScale s q * a * Real.exp (-a * (t - s.time)))
      else sensorRate θ s q * drivenSensor θ s q t := by
    by_cases h : s.aux 0 q = .ready
    · simp [h, cur q]
    · simp only [h, ite_false]
      rcases hm : s.aux 0 q with _ | _ | _ | _
      · exact absurd hm h
      · simp [auxDrain, sensorRate, protectedReadyRate, hm, genValues]
      · simp [auxDrain, sensorRate, protectedReadyRate, hm, genValues]
      · simp [auxDrain, sensorRate, protectedReadyRate, hm, genValues]
  cases c with
  | q =>
    rcases hm : s.main 0 with _ | _ | _
    · simp [field, hm, driveEq, genRhs, genValues]
    · simp [field, hm, genRhs, genValues]
    · simp [field, hm, genRhs, genValues]
  | m q =>
    by_cases h : s.aux 0 q = .ready
    · simp only [field, h, ite_true, cur q, genRhs, drivenRhs, genValues]
      ring
    · have d := drain q
      simp only [h, ite_false] at d
      simp only [field, h, ite_false, genRhs, drivenRhs, d]
      ring
  | z q => simp [field, noError, genRhs]
  | b => simp [field, markSum, genRhs]
  | energy =>
    have w : work θ s (genValues θ s t) 0 t = genWork θ s t := by
      simp only [work, noError, markSum, drain, Finset.sum_const_zero, add_zero, genWork, genMain]
      rcases hm : s.main 0 with _ | _ | _
      · simp [driveEq]
      · simp [genValues]
      · simp
    simp [field, w, genRhs, genValues]

/-- The explicit flow. No threshold is attached. -/
noncomputable def genDynamics {θ : Fin 1 → Parameters} (s : Snapshot 1) {T : ℝ}
    (ht : s.time < T) (hs : Tame s)
    (support : ∀ q o, s.raw 0 q = some o → o ≤ s.time ∧ T ≤ o + 1)
    (hp : ∀ d ∈ s.pending, T ≤ d.due) (gate : ∀ t ∈ Ico s.time T, Gate θ s t) :
    FlowDynamics θ s (genAt θ s T) where
  positive := ht
  path := genValues θ s
  initial := genValues_initial θ s
  final := rfl
  main_fixed := rfl
  aux_fixed := rfl
  raw_fixed := rfl
  queue_fixed := rfl
  continuous := fun i c => (continuous_iff_continuousAt.mpr fun t =>
    (genValues_derivative θ s t i c).continuousAt).continuousOn
  integrable := by
    intro i c
    apply ((genRhs_continuous θ s c).intervalIntegrable _ _).congr_uIoo
    intro t ht'
    rw [uIoo_of_lt (show s.time < (genAt θ s T).time from ht)] at ht'
    exact (gen_field hs (fun q o h =>
      ⟨(support q o h).1.trans ht'.1.le, ht'.2.trans_le (support q o h).2⟩)
      (gate t ⟨ht'.1.le, ht'.2⟩) i c).symm
  mark_integrable := by
    intro i q
    rw [Subsingleton.elim i 0]
    have hc : Continuous (fun t =>
        if ProtB s q then (1 / 2) * (θ 0).lm q * drivenSensor θ s q t else 0) := by
      by_cases hp : ProtB s q
      · simp only [hp, ite_true]; exact continuous_const.mul (drivenSensor_continuous θ s q)
      · simp only [hp, ite_false]; exact continuous_const
    apply (hc.intervalIntegrable _ _).congr_uIoo
    intro t ht'
    rw [uIoo_of_lt (show s.time < (genAt θ s T).time from ht)] at ht'
    exact (gen_markAct (gate t ⟨ht'.1.le, ht'.2⟩) q).symm
  integral_eq := by
    intro t ht' i c
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun v _ => genValues_derivative θ s v i c)
      ((genRhs_continuous θ s c).intervalIntegrable s.time t)
    rw [genValues_initial] at h
    have eq : (∫ v in s.time..t, field θ s (genValues θ s v) v i c) =
        ∫ v in s.time..t, genRhs θ s v c := by
      apply intervalIntegral.integral_congr_Ioo_of_le ht'.1
      intro v hv
      exact gen_field hs (fun q o h =>
        ⟨(support q o h).1.trans hv.1.le, (hv.2.trans_le ht'.2).trans_le (support q o h).2⟩)
        (gate v ⟨hv.1.le, hv.2.trans_le ht'.2⟩) i c
    rw [eq, h]
    ring
  raw_support := by
    intro i q o h
    rw [Subsingleton.elim i 0] at h
    exact support q o h
  pending_urgent := hp

end RecursiveLearning.Native.M4.Skew
