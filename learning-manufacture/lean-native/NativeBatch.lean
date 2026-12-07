import Training.SilentStep
import Training.FiringStep
import Training.JointRead

/-! # M1: the native batch step (feasibility study)

A rested single cell receives a *batch* of simultaneous pulses, one on each
port of a set `S ⊆ Fin 3`, all due at the present date. Target dichotomy:

* **fire**: the execution fires exactly once and every gain and the
  recovery rate are unchanged when the cell is back at rest;
* **silent**: no FIRE, each gain in `S` moves by one whole dose (clipped at
  its cap), every gain outside `S` and the recovery rate are unchanged.

Sections: 1 statement (`NativeBatchStep`); 2 basic facts (monotone firing
score); 3 singleton batch, both branches; 4 FIRE branch for every batch;
5 silent branch up to the end of the pulse for every batch; 6–7 assembly
of the target from the named obligation O1/O3 (`SettleWrite`,
`SettleWriteClipped`), stated as `Prop`s and taken as hypotheses; 8 O2
(early quiet) discharged. This file contains no `sorry`. The obligations
O1 and O3 are proved in `Training/NativeBatchWrite.lean` and
`Training/NativeBatchClip.lean`; the full target `native_batch_step` is in
`Training/NativeBatchClip.lean`. -/

namespace RecursiveLearning.Native.Batch
open KernelR.Hybrid Set MeasureTheory RecursiveLearning.Native

/-! ## 1. Statement -/

/-- The summed gain of the pulsed ports, `G_S = Σ_{p∈S} e^{z_p}`. -/
noncomputable def batchDrive (s : Snapshot 1) (S : Finset Port) : ℝ :=
  ∑ p ∈ S, Real.exp (s.x 0 (.z p))

/-- One delivery per listed port, all due at `t`, followed by `later`. -/
def batchQueue (t : ℝ) (L : List Port) (later : List (Delivery 1)) : List (Delivery 1) :=
  L.map (fun p => (⟨0, p, t⟩ : Delivery 1)) ++ later

/-- The exact native firing predicate of a batch from rest: the summed
pulse response reaches the realised FIRE level within the pulse. -/
def BatchFires (s : Snapshot 1) (S : Finset Port) (level : ℝ) : Prop :=
  ∃ t ∈ Icc s.time (s.time + 1), level ≤ readyPulse (s.x 0 .q) (batchDrive s S) s.time t

/-- The realised whole dose of port `q`: eight times the gap between its
ERROR entry and exit thresholds (`0.6` at nominal thresholds). -/
noncomputable def dose (θ : Fin 1 → Parameters) (q : Port) : ℝ :=
  8 * ((θ 0).thresholds.error q - (θ 0).thresholds.auxReady q)

/-- The admissible threshold family: nominal main, MARK and SILENT
levels, a realised FIRE level in `[19/20, 21/20]`, and per-port ERROR
thresholds in the low-entry regime of the existing legs. -/
structure BatchConfig (θ : Fin 1 → Parameters) (level : ℝ) : Prop where
  cell : CellConfig θ level
  fire : 19 / 20 ≤ level ∧ level ≤ 21 / 20
  entry : ∀ q, 7 / 100 ≤ (θ 0).thresholds.error q ∧ (θ 0).thresholds.error q ≤ 2 / 25
  exit : ∀ q, 1 / 200 ≤ (θ 0).thresholds.auxReady q ∧
    (θ 0).thresholds.auxReady q < (θ 0).thresholds.error q

theorem BatchConfig.port {θ : Fin 1 → Parameters} {level : ℝ} (c : BatchConfig θ level)
    (p : Port) :
    PortConfig θ p ((θ 0).thresholds.error p) ((θ 0).thresholds.auxReady p) level :=
  ⟨c.cell.fire, c.cell.fastEnd, c.cell.reopen, c.cell.mark, c.cell.silent, rfl, rfl,
    c.cell.ordered⟩

/-- The end of a batch step, as the M1 bridge needs it. -/
def BatchOutcome (θ : Fin 1 → Parameters) (level : ℝ) (s : Snapshot 1) (S : Finset Port)
    (later : List (Delivery 1)) (rest : ℝ) : Prop :=
  ∃ u n, Runs θ s u n ∧ RestState θ u ∧ u.time = rest ∧ u.pending = later ∧
    u.x 0 .b = s.x 0 .b ∧
    ((BatchFires s S level ∧ n = 1 ∧ ∀ q, u.x 0 (.z q) = s.x 0 (.z q)) ∨
     (¬ BatchFires s S level ∧ n = 0 ∧
        (∀ q ∈ S, u.x 0 (.z q) = min (s.x 0 (.z q) + dose θ q) (Real.log ((θ 0).cap q))) ∧
        (∀ q ∉ S, u.x 0 (.z q) = s.x 0 (.z q))))

/-- **Target statement of M1** (`native_batch_step`). The batch is given as
a duplicate-free list `L` of ports, so that the queue is a concrete list.
No firing margin is needed for the dichotomy itself:
`BatchFires` is decided by excluded middle. The margin is what makes the
branch *predictable* from discrete data (see `batchFires_mono`). -/
def NativeBatchStep : Prop :=
  ∀ {θ ε level rest} {s : Snapshot 1} {L : List Port} {later : List (Delivery 1)},
    @PhysicalBox 1 θ ε → BatchConfig θ level → RestState θ s →
    (7 / 100 ≤ s.x 0 .b ∧ s.x 0 .b ≤ 1 / 10) → L.Nodup →
    s.pending = batchQueue s.time L later → s.time + 24 ≤ rest →
    (∀ d ∈ later, rest ≤ d.due) →
    BatchOutcome θ level s L.toFinset later rest

/-! ## 2. Basic facts -/

theorem batchDrive_singleton (s : Snapshot 1) (p : Port) :
    batchDrive s {p} = Real.exp (s.x 0 (.z p)) := by
  simp [batchDrive]

theorem batchDrive_nonneg (s : Snapshot 1) (S : Finset Port) : 0 ≤ batchDrive s S :=
  Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

/-- Monotonicity of the firing predicate in the summed gain: the branch is
a monotone function of `G_S` (the score M2 needs). -/
theorem batchFires_mono {s s' : Snapshot 1} {S S' : Finset Port} {level : ℝ}
    (time : s'.time = s.time) (charge : s'.x 0 .q = s.x 0 .q)
    (more : batchDrive s S ≤ batchDrive s' S') (h : BatchFires s S level) :
    BatchFires s' S' level := by
  obtain ⟨t, ht, hl⟩ := h
  refine ⟨t, by rw [time]; exact ht, ?_⟩
  have r := response_nonnegative (show 0 ≤ t - s.time by linarith [ht.1])
  have := mul_le_mul_of_nonneg_right more r
  unfold readyPulse at hl ⊢
  rw [time, charge]
  linarith

/-- Adding a port to a batch can only help it fire. -/
theorem batchFires_subset {s : Snapshot 1} {S S' : Finset Port} {level : ℝ}
    (sub : S ⊆ S') (h : BatchFires s S level) : BatchFires s S' level :=
  batchFires_mono rfl rfl
    (Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => (Real.exp_pos _).le) h

/-- The room hypothesis of the silent leg keeps the write below the cap,
so the clipped dose equals the whole dose. -/
theorem min_dose_of_room {θ ε} (box : @PhysicalBox 1 θ ε) {z : ℝ} {q : Port}
    (room : Real.exp (z + dose θ q) ≤ 7 / 2) :
    min (z + dose θ q) (Real.log ((θ 0).cap q)) = z + dose θ q := by
  apply min_eq_left
  have capLow := (box.2 0 q).1.1
  change 4 * (1 - ε) ≤ (θ 0).cap q at capLow
  have eps := box.epsilon_bounds.2
  rw [Real.le_log_iff_exp_le (box.cap_positive 0 q)]
  linarith

/-- A rested cell under a batch whose summed gain is at most `64/5` stays
below every admissible FIRE level for its first `17/360` units: every
sensor of the batch is SILENT before any FIRE. -/
theorem batch_early_quiet {θ ε} {s : Snapshot 1} (_box : @PhysicalBox 1 θ ε)
    (state : RestState θ s) {G level : ℝ} (hG0 : 0 ≤ G) (hG : G ≤ 64 / 5)
    (fire : 19 / 20 ≤ level) :
    ∀ t ∈ Icc s.time (s.time + 17 / 360), readyPulse (s.x 0 .q) G s.time t < level := by
  intro t ht
  have h₀ : 0 ≤ t - s.time := by linarith [ht.1]
  have resp := response_upper h₀
  have respPos := response_nonnegative h₀
  have small : response (t - s.time) ≤ 7 / 5 * (17 / 360) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr a_coarse_bounds.2.le) h₀, a_coarse_bounds.1, ht.2]
  have drive := mul_le_mul hG small respPos (by norm_num)
  have drive' := mul_le_mul_of_nonneg_left small hG0
  have decay := decay_upper (show s.x 0 .q - 1 / 10 ≤ 1 / 10000 by linarith [state.charge.2])
    (by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) h₀
  dsimp only [readyPulse]
  nlinarith

/-! ## 3. The singleton batch -/

/-- **The batch step for one port**, both branches, from the existing
one-port legs `silent_step_exists` and `firing_step_exists`. The silent
branch keeps the write strictly under the cap (`room`). -/
theorem native_batch_step_singleton {θ ε level rest} {s : Snapshot 1} {p : Port}
    {later : List (Delivery 1)}
    (box : @PhysicalBox 1 θ ε) (config : BatchConfig θ level) (state : RestState θ s)
    (recovery : 7 / 100 ≤ s.x 0 .b ∧ s.x 0 .b ≤ 1 / 10)
    (queue : s.pending = batchQueue s.time [p] later)
    (wait : s.time + 22 ≤ rest) (laterDue : ∀ d ∈ later, rest ≤ d.due)
    (room : Real.exp (s.x 0 (.z p) + dose θ p) ≤ 7 / 2) :
    BatchOutcome θ level s {p} later rest := by
  have q' : s.pending = (⟨0, p, s.time⟩ : Delivery 1) :: later := by
    simpa [batchQueue] using queue
  by_cases fires : BatchFires s {p} level
  · obtain ⟨u, run, rested, date, pend, gains, b, _⟩ :=
      firing_step_exists box (config.port p) config.fire (config.entry p) (config.exit p)
        state recovery q' wait laterDue (by simpa [BatchFires, batchDrive_singleton] using fires)
    exact ⟨u, 1, run, rested, date, pend, b, Or.inl ⟨fires, rfl, gains⟩⟩
  · have silent : ∀ t ∈ Icc s.time (s.time + 1),
        readyPulse (s.x 0 .q) (Real.exp (s.x 0 (.z p))) s.time t < level := by
      intro t ht
      by_contra h
      exact fires ⟨t, ht, by rw [batchDrive_singleton]; exact not_lt.mp h⟩
    obtain ⟨u, run, rested, date, pend, gain, others, b⟩ :=
      silent_step_exists box (config.port p) config.fire (config.entry p) (config.exit p)
        state q' wait laterDue silent room
    refine ⟨u, 0, run, rested, date, pend, b, Or.inr ⟨fires, rfl, ?_, ?_⟩⟩
    · intro q hq
      rw [Finset.mem_singleton] at hq
      subst hq
      rw [min_dose_of_room box room, gain]
      rfl
    · intro q hq
      exact others q (by simpa using hq)


/-! ## 4. The FIRE branch for every batch -/

/-- The state after the admission of every listed delivery due now. -/
def admitAll (s : Snapshot 1) (L : List Port) (later : List (Delivery 1)) : Snapshot 1 :=
  { s with raw := fun i q => if q ∈ L then some s.time else s.raw i q, pending := later }

/-- Same-date admission of a batch: the arrivals are taken one after the
other at the present date, in list order, and nothing else moves. -/
theorem admit_all_runs {θ : Fin 1 → Parameters} :
    ∀ (L : List Port) (s : Snapshot 1) (later : List (Delivery 1)), L.Nodup →
      s.pending = batchQueue s.time L later → (∀ q ∈ L, s.raw 0 q = none) →
      Runs θ s (admitAll s L later) 0
  | [], s, later, _, queue, _ => by
      have eq : admitAll s [] later = s := by
        cases s
        simp only [batchQueue, List.map_nil, List.nil_append] at queue
        simp [admitAll, queue]
      rw [eq]
      exact Runs.nil s
  | p :: L, s, later, nd, queue, free => by
      have nd' := List.nodup_cons.mp nd
      let a : Snapshot 1 :=
        { (setRaw s 0 p (some s.time)) with pending := [] ++ batchQueue s.time L later }
      have run₁ : Runs θ s a 0 :=
        Runs.jump (.arrive s ⟨0, p, s.time⟩ [] (batchQueue s.time L later)
          (by simpa [batchQueue] using queue) rfl (free p (by simp))) rfl
      have run₂ := admit_all_runs (θ := θ) L a later nd'.2 (by simp [a, setRaw])
        (fun q hq => by
          have hne : q ≠ p := fun h => nd'.1 (h ▸ hq)
          simpa [a, setRaw, Function.update, hne] using free q (by simp [hq]))
      have eq : admitAll a L later = admitAll s (p :: L) later := by
        simp only [admitAll, a, setRaw]
        congr 1
        funext i q
        have hi : i = 0 := Subsingleton.elim _ _
        subst hi
        by_cases hq : q = p
        · subst hq; simp
        · simp [Function.update, hq]
      rw [← eq]
      exact run₁.append run₂

/-- **The FIRE branch of the batch step, for every batch.** If the summed
response of the batch reaches the FIRE level within the pulse, and not
before every sensor of the batch is SILENT (`early`, automatic for
`G_S ≤ 64/5` by `batch_early_quiet`), the cell fires exactly once and comes
back to rest with every gain and the recovery rate unchanged. Built from
`Driven` (any number of live pulses) and `fire_rest_exists` (any number of
SILENT sensors at the FIRE). -/
theorem batch_fire_exists {θ ε level rest} {s : Snapshot 1} {L : List Port}
    {later : List (Delivery 1)}
    (box : @PhysicalBox 1 θ ε) (config : BatchConfig θ level) (state : RestState θ s)
    (recovery : 7 / 100 ≤ s.x 0 .b ∧ s.x 0 .b ≤ 1 / 10) (nd : L.Nodup)
    (queue : s.pending = batchQueue s.time L later)
    (wait : s.time + 22 ≤ rest) (laterDue : ∀ d ∈ later, rest ≤ d.due)
    (early : ∀ t ∈ Icc s.time (s.time + 17 / 360),
      readyPulse (s.x 0 .q) (batchDrive s L.toFinset) s.time t < level)
    (fires : BatchFires s L.toFinset level) :
    ∃ u tf, Emits θ s u [(0, tf)] ∧ s.time + 17 / 360 < tf ∧ tf ≤ s.time + 1 ∧
      readyPulse (s.x 0 .q) (batchDrive s L.toFinset) s.time tf = level ∧
      RestState θ u ∧ u.time = rest ∧ u.pending = later ∧
      (∀ q, u.x 0 (.z q) = s.x 0 (.z q)) ∧ u.x 0 .b = s.x 0 .b := by
  let G := batchDrive s L.toFinset
  let pulse := fun t => readyPulse (s.x 0 .q) G s.time t
  have pulseCont : Continuous pulse := by
    dsimp only [pulse, readyPulse, response]
    fun_prop
  obtain ⟨t₁, ht₁, high⟩ := fires
  obtain ⟨tf, after, before, hit, first⟩ := first_hit pulseCont ht₁.1
    (early s.time ⟨le_rfl, by linarith⟩) high
  have late : s.time + 17 / 360 < tf := by
    by_contra h
    have bound := early tf ⟨after.le, not_lt.mp h⟩
    have same : pulse tf = level := hit
    have bound' : pulse tf < level := bound
    linarith
  have tfLe : tf ≤ s.time + 1 := before.trans ht₁.2
  let K := s.time + 1
  -- Same-date admission of the whole batch.
  let a₀ := admitAll s L later
  have run₀ : Runs θ s a₀ 0 := admit_all_runs L s later nd queue (fun q _ => state.raw q)
  have time₀ : a₀.time = s.time := rfl
  have aux₀ (q : Port) : a₀.aux 0 q = .ready := state.aux q
  have raw₀ (q : Port) : a₀.raw 0 q = if q ∈ L then some s.time else none := by
    simp [a₀, admitAll, state.raw]
  have rawIn (q : Port) (h : q ∈ L) : a₀.raw 0 q = some s.time := by rw [raw₀]; simp [h]
  have rawOut (q : Port) (h : q ∉ L) : a₀.raw 0 q = none := by rw [raw₀]; simp [h]
  have live (q : Port) (h : a₀.raw 0 q ≠ none) : q ∈ L := by
    by_contra hn
    exact h (rawOut q hn)
  have scaleIn (q : Port) (h : q ∈ L) : rawScale a₀ q = 1 := by
    show rawInputScale (a₀.raw 0 q) s.time = 1
    rw [rawIn q h]
    simp [rawInputScale]
  have amplitude : drivenAmplitude a₀ = G := by
    unfold drivenAmplitude
    have term (q : Port) : Real.exp (a₀.x 0 (.z q)) * rawScale a₀ q =
        if q ∈ L.toFinset then Real.exp (s.x 0 (.z q)) else 0 := by
      by_cases h : q ∈ L
      · rw [scaleIn q h]; simp [h]; rfl
      · rw [rawScale_none (rawOut q h)]; simp [h]
    simp only [term]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rfl
  have busyIff (q : Port) : Busy a₀ q ↔ q ∈ L := by
    constructor
    · intro hb
      rcases hb with hb | hb
      · exact absurd (aux₀ q) hb
      · exact live q hb
    · intro h
      exact Or.inr (by rw [rawIn q h]; simp)
  -- The planned MARK dates.
  choose lat early_l quick_l root_l prior_l using fun q : Port =>
    box.first_sensor_crossing 0 q (state.sensors q).1 (state.sensors q).2 (start := s.time)
  let M : Port → ℝ := fun q => s.time + lat q
  have markSpan (q : Port) : 0 ≤ decayTime 1 (4 / 5) ((θ 0).lm q) ∧
      decayTime 1 (4 / 5) ((θ 0).lm q) ≤ 1 / 45 := by
    have form : decayTime 1 (4 / 5) ((θ 0).lm q) = Real.log (5 / 4) / (θ 0).lm q := by
      unfold decayTime
      norm_num
    rw [form]
    exact ⟨(box.aux_durations_positive 0 q).1.le, box.mark_duration_upper 0 q⟩
  have aboveK (q : Port) (S : ℝ) (hS : s.time ≤ S) :
      (θ 0).thresholds.error q < (4 / 5) * Real.exp (-(θ 0).ls q * (K - S)) := by
    obtain ⟨lo, hi⟩ := config.entry q
    have long : 1 < decayTime (4 / 5) ((θ 0).thresholds.error q) ((θ 0).ls q) :=
      (low_entry_silent_duration box q ⟨lo, hi⟩).1
    apply decay_above (by norm_num) (by linarith) (box.rates_positive 0 q).2.1
    show s.time + 1 - S < _
    linarith
  have sensorIn (q : Port) (h : q ∈ L) (t : ℝ) : drivenSensor θ a₀ q t =
      auxPulse (s.x 0 (.m q)) ((θ 0).inputGain q) s.time t := by
    rw [drivenSensor_ready (aux₀ q), scaleIn q h, mul_one]
    rfl
  have sensorOut (q : Port) (h : q ∉ L) (t : ℝ) :
      drivenSensor θ a₀ q t = relax (1 / 2) (1 / 40) (s.x 0 (.m q)) s.time t := by
    rw [drivenSensor_ready (aux₀ q), rawScale_none (rawOut q h), mul_zero,
      auxPulse_zero_eq_relax]
    rfl
  have plan : Plan θ a₀ M tf K level := {
    driven := ⟨state.main, fun q => by rw [aux₀ q]; decide⟩
    time := after.le
    horizon := tfLe
    fire := config.cell.fire
    mark := config.cell.mark
    silent := config.cell.silent
    charge := fun t ht => by
      rw [amplitude]
      exact first t ht
    raw := fun q o h => by
      rw [rawIn q (live q (by rw [h]; simp))] at h
      obtain rfl := Option.some.inj h
      exact ⟨le_rfl, tfLe⟩
    pending := fun d hd => by
      have due := laterDue d hd
      linarith
    quiet := fun q _ _ => lt_of_le_of_lt (state.sensors q).2 (by norm_num)
    ready := fun q _ hr => by
      have hq := live q hr
      refine ⟨by show s.time ≤ s.time + lat q; linarith [early_l q], fun t ht => ?_, ?_⟩
      · rw [sensorIn q hq]; exact prior_l q t ht
      · rw [sensorIn q hq]; exact root_l q
    marked := fun q hm => by rw [aux₀ q] at hm; cases hm
    silenced := fun q hm => by rw [aux₀ q] at hm; cases hm
    above := fun q _ => by
      rw [silentEnd_ready (aux₀ q)]
      exact aboveK q _ (by show s.time ≤ s.time + lat q + _; linarith [early_l q, (markSpan q).1]) }
  have complete : Complete θ a₀ M tf :=
    ⟨fun q _ _ => by
      show s.time + lat q + _ < tf
      linarith [quick_l q, (markSpan q).2],
     fun q hm => by rw [aux₀ q] at hm; cases hm⟩
  obtain ⟨e, run₁, fin⟩ := driven_run_exists box M tf K level a₀ plan complete
  have pre : Runs θ s e 0 := run₀.append run₁
  obtain ⟨preExec, _⟩ := id pre
  have inv := ParameterExecution.physical_invariant preExec
    (cell_threshold_bounds config.cell config.fire) box state.physical
  have eCharge : e.x 0 .q = level := by
    rw [fin.charge, amplitude]
    exact hit
  have ports : ∀ q, FiredPort θ e s.time q := by
    intro q
    by_cases hq : q ∈ L
    · obtain ⟨mode, value⟩ := fin.busy q ((busyIff q).mpr hq)
      obtain ⟨lo, hi⟩ := config.entry q
      obtain ⟨floor, below⟩ := config.exit q
      refine Or.inr ⟨mode, lo, hi, floor, below, s.time,
        M q + decayTime 1 (4 / 5) ((θ 0).lm q),
        by rw [fin.raw]; exact rawIn q hq, le_rfl, ?_, ?_, ?_, ?_, ?_⟩
      · show s.time ≤ s.time + lat q + _; linarith [early_l q, (markSpan q).1]
      · show s.time + lat q + _ < s.time + 1 / 2; linarith [quick_l q, (markSpan q).2]
      · rw [fin.time]; exact after.le
      · rw [fin.time]; exact tfLe
      · rw [value, silentEnd_ready (aux₀ q), fin.time]
    · obtain ⟨mode, value⟩ := fin.idle q (fun hb => hq ((busyIff q).mp hb))
      refine Or.inl ⟨mode, by rw [fin.raw]; exact rawOut q hq, ?_⟩
      rw [value, sensorOut q hq]
      exact relax_restBand after.le (state.sensors q)
  obtain ⟨u, tail, rested, date, pend, gains, b, _⟩ :=
    fire_rest_exists (D := s.time) (rest := rest) box config.cell config.fire inv fin.main eCharge
      (by rw [fin.recovery]; exact recovery)
      (by rw [fin.time]; exact ⟨after.le, tfLe⟩) ports wait
      (by
        intro d hd
        rw [fin.queue] at hd
        exact laterDue d hd)
  refine ⟨u, tf, ?_, late, tfLe, hit, rested, date, ?_, ?_, ?_⟩
  · have whole := pre.emits.append tail
    rw [fin.time] at whole
    simpa using whole
  · rw [pend, fin.queue]
    rfl
  · intro q
    rw [gains q, fin.gains q]
    rfl
  · rw [b, fin.recovery]
    rfl

/-- The FIRE branch in the form of `BatchOutcome`. -/
theorem native_batch_step_fire {θ ε level rest} {s : Snapshot 1} {L : List Port}
    {later : List (Delivery 1)}
    (box : @PhysicalBox 1 θ ε) (config : BatchConfig θ level) (state : RestState θ s)
    (recovery : 7 / 100 ≤ s.x 0 .b ∧ s.x 0 .b ≤ 1 / 10) (nd : L.Nodup)
    (queue : s.pending = batchQueue s.time L later)
    (wait : s.time + 22 ≤ rest) (laterDue : ∀ d ∈ later, rest ≤ d.due)
    (early : ∀ t ∈ Icc s.time (s.time + 17 / 360),
      readyPulse (s.x 0 .q) (batchDrive s L.toFinset) s.time t < level)
    (fires : BatchFires s L.toFinset level) :
    BatchOutcome θ level s L.toFinset later rest := by
  obtain ⟨u, tf, ⟨e, he⟩, _, _, _, rested, date, pend, gains, b⟩ :=
    batch_fire_exists box config state recovery nd queue wait laterDue early fires
  exact ⟨u, 1, ⟨e, by rw [he]; rfl⟩, rested, date, pend, b, Or.inl ⟨fires, rfl, gains⟩⟩

/-- The FIRE branch with the early-quiet side condition discharged, for
every batch whose summed gain is at most `64/5` (every batch of at most two
ports, every batch in the tight `ε = 3/1000` box, and three-port batches
below `64/5` in the wide box). -/
theorem native_batch_step_fire_of_le {θ ε level rest} {s : Snapshot 1} {L : List Port}
    {later : List (Delivery 1)}
    (box : @PhysicalBox 1 θ ε) (config : BatchConfig θ level) (state : RestState θ s)
    (recovery : 7 / 100 ≤ s.x 0 .b ∧ s.x 0 .b ≤ 1 / 10) (nd : L.Nodup)
    (queue : s.pending = batchQueue s.time L later)
    (wait : s.time + 22 ≤ rest) (laterDue : ∀ d ∈ later, rest ≤ d.due)
    (small : batchDrive s L.toFinset ≤ 64 / 5)
    (fires : BatchFires s L.toFinset level) :
    BatchOutcome θ level s L.toFinset later rest :=
  native_batch_step_fire box config state recovery nd queue wait laterDue
    (batch_early_quiet box state (batchDrive_nonneg _ _) small config.fire.1) fires

/-- Every batch of at most two ports has summed gain at most `64/5`. -/
theorem batchDrive_le_of_card {θ ε} {s : Snapshot 1} (box : @PhysicalBox 1 θ ε)
    (state : RestState θ s) {S : Finset Port} (card : S.card ≤ 2) : batchDrive s S ≤ 64 / 5 := by
  have each : ∀ p ∈ S, Real.exp (s.x 0 (.z p)) ≤ 22 / 5 := fun p _ => rest_gain_bound box state p
  have h := Finset.sum_le_card_nsmul S _ _ each
  have c : (S.card : ℝ) ≤ 2 := by exact_mod_cast card
  simp only [nsmul_eq_mul] at h
  unfold batchDrive
  nlinarith

/-! ## 5. The silent branch up to the end of the pulse, for every batch -/

/-- The state after the expiry of every listed pulse. -/
def expireAll (s : Snapshot 1) (L : List Port) : Snapshot 1 :=
  { s with raw := fun i q => if q ∈ L then none else s.raw i q }

/-- Same-date expiry of the pulses of a batch, one `rawEnd` jump each. -/
theorem expire_all_runs {θ : Fin 1 → Parameters} (o : ℝ) :
    ∀ (L : List Port) (s : Snapshot 1), L.Nodup → s.time = o + 1 →
      (∀ q ∈ L, s.raw 0 q = some o) → Runs θ s (expireAll s L) 0
  | [], s, _, _, _ => by
      have eq : expireAll s [] = s := by cases s; simp [expireAll]
      rw [eq]
      exact Runs.nil s
  | p :: L, s, nd, due, live => by
      have nd' := List.nodup_cons.mp nd
      have run₁ : Runs θ s (setRaw s 0 p none) 0 :=
        Runs.jump (.rawEnd s 0 p o (live p (by simp)) due) rfl
      have run₂ := expire_all_runs (θ := θ) o L (setRaw s 0 p none) nd'.2 due
        (fun q hq => by
          have hne : q ≠ p := fun h => nd'.1 (h ▸ hq)
          simpa [setRaw, Function.update, hne] using live q (by simp [hq]))
      have eq : expireAll (setRaw s 0 p none) L = expireAll s (p :: L) := by
        simp only [expireAll, setRaw]
        congr 1
        funext i q
        have hi : i = 0 := Subsingleton.elim _ _
        subst hi
        by_cases hq : q = p
        · subst hq; simp
        · simp [Function.update, hq]
      rw [← eq]
      exact run₁.append run₂

/-- **The silent branch up to the end of the pulse, for every batch.** If
the summed response stays below the FIRE level through the pulse, the
cell runs to the end of the pulse with no FIRE: every sensor of the batch
goes through MARK into SILENT (in whatever order its own rates give),
every pulse expires, and no gain and no recovery rate moves. Each batch
sensor is then above its ERROR entry threshold and decays from `4/5` from
its own SILENT date `S_q`, which falls within the first `1/20` units. -/
theorem batch_silent_entry {θ ε level} {s : Snapshot 1} {L : List Port}
    {later : List (Delivery 1)}
    (box : @PhysicalBox 1 θ ε) (config : BatchConfig θ level) (state : RestState θ s)
    (nd : L.Nodup) (queue : s.pending = batchQueue s.time L later)
    (laterDue : ∀ d ∈ later, s.time + 1 ≤ d.due)
    (silent : ∀ t ∈ Icc s.time (s.time + 1),
      readyPulse (s.x 0 .q) (batchDrive s L.toFinset) s.time t < level) :
    ∃ e, Runs θ s e 0 ∧ e.time = s.time + 1 ∧ e.main 0 = .ready ∧
      e.x 0 .q = readyPulse (s.x 0 .q) (batchDrive s L.toFinset) s.time (s.time + 1) ∧
      (∀ q, e.raw 0 q = none) ∧ e.pending = later ∧
      (∀ q, e.x 0 (.z q) = s.x 0 (.z q)) ∧ e.x 0 .b = s.x 0 .b ∧
      (∀ q ∈ L, e.aux 0 q = .silent ∧ (θ 0).thresholds.error q < e.x 0 (.m q) ∧
        ∃ S, s.time ≤ S ∧ S < s.time + 1 / 20 ∧
          e.x 0 (.m q) = (4 / 5) * Real.exp (-(θ 0).ls q * (e.time - S))) ∧
      (∀ q ∉ L, e.aux 0 q = .ready ∧ RestBand (e.x 0 (.m q))) := by
  let G := batchDrive s L.toFinset
  let H := s.time + 1
  let a₀ := admitAll s L later
  have run₀ : Runs θ s a₀ 0 := admit_all_runs L s later nd queue (fun q _ => state.raw q)
  have aux₀ (q : Port) : a₀.aux 0 q = .ready := state.aux q
  have raw₀ (q : Port) : a₀.raw 0 q = if q ∈ L then some s.time else none := by
    simp [a₀, admitAll, state.raw]
  have rawIn (q : Port) (h : q ∈ L) : a₀.raw 0 q = some s.time := by rw [raw₀]; simp [h]
  have rawOut (q : Port) (h : q ∉ L) : a₀.raw 0 q = none := by rw [raw₀]; simp [h]
  have live (q : Port) (h : a₀.raw 0 q ≠ none) : q ∈ L := by
    by_contra hn
    exact h (rawOut q hn)
  have scaleIn (q : Port) (h : q ∈ L) : rawScale a₀ q = 1 := by
    show rawInputScale (a₀.raw 0 q) s.time = 1
    rw [rawIn q h]
    simp [rawInputScale]
  have amplitude : drivenAmplitude a₀ = G := by
    unfold drivenAmplitude
    have term (q : Port) : Real.exp (a₀.x 0 (.z q)) * rawScale a₀ q =
        if q ∈ L.toFinset then Real.exp (s.x 0 (.z q)) else 0 := by
      by_cases h : q ∈ L
      · rw [scaleIn q h]; simp [h]; rfl
      · rw [rawScale_none (rawOut q h)]; simp [h]
    simp only [term]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rfl
  have busyIff (q : Port) : Busy a₀ q ↔ q ∈ L := by
    constructor
    · intro hb
      rcases hb with hb | hb
      · exact absurd (aux₀ q) hb
      · exact live q hb
    · intro h
      exact Or.inr (by rw [rawIn q h]; simp)
  choose lat early_l quick_l root_l prior_l using fun q : Port =>
    box.first_sensor_crossing 0 q (state.sensors q).1 (state.sensors q).2 (start := s.time)
  let M : Port → ℝ := fun q => s.time + lat q
  have markSpan (q : Port) : 0 ≤ decayTime 1 (4 / 5) ((θ 0).lm q) ∧
      decayTime 1 (4 / 5) ((θ 0).lm q) ≤ 1 / 45 := by
    have form : decayTime 1 (4 / 5) ((θ 0).lm q) = Real.log (5 / 4) / (θ 0).lm q := by
      unfold decayTime
      norm_num
    rw [form]
    exact ⟨(box.aux_durations_positive 0 q).1.le, box.mark_duration_upper 0 q⟩
  have aboveH (q : Port) (S : ℝ) (hS : s.time ≤ S) :
      (θ 0).thresholds.error q < (4 / 5) * Real.exp (-(θ 0).ls q * (H - S)) := by
    obtain ⟨lo, hi⟩ := config.entry q
    have long : 1 < decayTime (4 / 5) ((θ 0).thresholds.error q) ((θ 0).ls q) :=
      (low_entry_silent_duration box q ⟨lo, hi⟩).1
    apply decay_above (by norm_num) (by linarith) (box.rates_positive 0 q).2.1
    show s.time + 1 - S < _
    linarith
  have sensorIn (q : Port) (h : q ∈ L) (t : ℝ) : drivenSensor θ a₀ q t =
      auxPulse (s.x 0 (.m q)) ((θ 0).inputGain q) s.time t := by
    rw [drivenSensor_ready (aux₀ q), scaleIn q h, mul_one]
    rfl
  have sensorOut (q : Port) (h : q ∉ L) (t : ℝ) :
      drivenSensor θ a₀ q t = relax (1 / 2) (1 / 40) (s.x 0 (.m q)) s.time t := by
    rw [drivenSensor_ready (aux₀ q), rawScale_none (rawOut q h), mul_zero,
      auxPulse_zero_eq_relax]
    rfl
  have plan : Plan θ a₀ M H H level := {
    driven := ⟨state.main, fun q => by rw [aux₀ q]; decide⟩
    time := by show s.time ≤ s.time + 1; linarith
    horizon := le_rfl
    fire := config.cell.fire
    mark := config.cell.mark
    silent := config.cell.silent
    charge := fun t ht => by
      rw [amplitude]
      exact silent t ⟨ht.1, ht.2.le⟩
    raw := fun q o h => by
      rw [rawIn q (live q (by rw [h]; simp))] at h
      obtain rfl := Option.some.inj h
      exact ⟨le_rfl, le_rfl⟩
    pending := fun d hd => laterDue d hd
    quiet := fun q _ _ => lt_of_le_of_lt (state.sensors q).2 (by norm_num)
    ready := fun q _ hr => by
      have hq := live q hr
      refine ⟨by show s.time ≤ s.time + lat q; linarith [early_l q], fun t ht => ?_, ?_⟩
      · rw [sensorIn q hq]; exact prior_l q t ht
      · rw [sensorIn q hq]; exact root_l q
    marked := fun q hm => by rw [aux₀ q] at hm; cases hm
    silenced := fun q hm => by rw [aux₀ q] at hm; cases hm
    above := fun q _ => by
      rw [silentEnd_ready (aux₀ q)]
      exact aboveH q _ (by show s.time ≤ s.time + lat q + _; linarith [early_l q, (markSpan q).1]) }
  have complete : Complete θ a₀ M H :=
    ⟨fun q _ _ => by
      show s.time + lat q + _ < s.time + 1
      linarith [quick_l q, (markSpan q).2],
     fun q hm => by rw [aux₀ q] at hm; cases hm⟩
  obtain ⟨e₁, run₁, fin⟩ := driven_run_exists box M H H level a₀ plan complete
  have liveE : ∀ q ∈ L, e₁.raw 0 q = some s.time := fun q hq => by rw [fin.raw]; exact rawIn q hq
  have run₂ := expire_all_runs (θ := θ) s.time L e₁ nd fin.time liveE
  refine ⟨expireAll e₁ L, (run₀.append run₁).append run₂, fin.time, fin.main, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · show e₁.x 0 .q = _
    rw [fin.charge, amplitude]
    rfl
  · intro q
    show (if q ∈ L then none else e₁.raw 0 q) = none
    by_cases hq : q ∈ L
    · simp [hq]
    · simp only [hq, ite_false]
      rw [fin.raw]
      exact rawOut q hq
  · show e₁.pending = later
    rw [fin.queue]
    rfl
  · intro q
    show e₁.x 0 (.z q) = _
    rw [fin.gains q]
    rfl
  · show e₁.x 0 .b = _
    rw [fin.recovery]
    rfl
  · intro q hq
    obtain ⟨mode, value⟩ := fin.busy q ((busyIff q).mpr hq)
    have v : e₁.x 0 (.m q) = (4 / 5) * Real.exp (-(θ 0).ls q *
        (H - (M q + decayTime 1 (4 / 5) ((θ 0).lm q)))) := by
      rw [value, silentEnd_ready (aux₀ q)]
    refine ⟨mode, ?_, M q + decayTime 1 (4 / 5) ((θ 0).lm q), ?_, ?_, ?_⟩
    · show _ < e₁.x 0 (.m q)
      rw [v]
      exact aboveH q _ (by show s.time ≤ s.time + lat q + _; linarith [early_l q, (markSpan q).1])
    · show s.time ≤ s.time + lat q + _; linarith [early_l q, (markSpan q).1]
    · show s.time + lat q + _ < s.time + 1 / 20; linarith [quick_l q, (markSpan q).2]
    · show e₁.x 0 (.m q) = _
      rw [v]
      show _ = (4 / 5) * Real.exp (-(θ 0).ls q * (e₁.time - _))
      rw [fin.time]
  · intro q hq
    obtain ⟨mode, value⟩ := fin.idle q (fun hb => hq ((busyIff q).mp hb))
    refine ⟨mode, ?_⟩
    show RestBand (e₁.x 0 (.m q))
    rw [value, sensorOut q hq]
    exact relax_restBand (by show s.time ≤ s.time + 1; linarith) (state.sensors q)

/-- In the tight fabrication box (`ε = 3/1000`) every batch, three ports
included, has summed gain at most `64/5`. -/
theorem batchDrive_le_of_tight {θ ε} {s : Snapshot 1} (box : @PhysicalBox 1 θ ε)
    (tight : ε = 3 / 1000) (state : RestState θ s) (S : Finset Port) :
    batchDrive s S ≤ 64 / 5 := by
  have each : ∀ p ∈ S, Real.exp (s.x 0 (.z p)) ≤ 4 * (1 + 3 / 1000) := by
    intro p _
    have cap := (box.2 0 p).1.2
    change (θ 0).cap p ≤ 4 * (1 + ε) at cap
    have h := Real.exp_le_exp.mpr (state.caps p)
    rw [Real.exp_log (box.cap_positive 0 p)] at h
    rw [tight] at cap
    linarith
  have h := Finset.sum_le_card_nsmul S _ _ each
  have c : (S.card : ℝ) ≤ 3 := by
    have := Finset.card_le_univ S
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  simp only [nsmul_eq_mul] at h
  unfold batchDrive
  nlinarith

/-! ## 6. Conditional assembly of `native_batch_step`

The one missing native piece is the multi-port write after the pulse. It
is stated here as a `Prop` and used as a hypothesis, so the assembly below
is a proved theorem (no `sorry`). -/

/-- **Obligation O1 (multi-port settle-and-write).** From the end of a
silent batch pulse (every batch sensor SILENT above its ERROR entry
threshold, decaying from `4/5` since a date in the first `1/20` units of
the pulse; every other sensor resting; no live pulse; main charge below
FIRE), the cell reaches rest at `rest` without firing. Each batch gain
moves by one whole dose, every other gain and the recovery rate stay put.
This is `silent_write_exists` for several, possibly overlapping, ERROR
sections. With `L = []` it is the plain quiet wait to rest. -/
def SettleWrite (θ : Fin 1 → Parameters) (level : ℝ) : Prop :=
  ∀ (e : Snapshot 1) (L : List Port) (rest : ℝ), L.Nodup →
    ParameterPhysicalInvariant θ e → e.main 0 = .ready →
    (1 / 10 ≤ e.x 0 .q ∧ e.x 0 .q < level) → (∀ q, e.raw 0 q = none) →
    (∀ q ∈ L, e.aux 0 q = .silent ∧ (θ 0).thresholds.error q < e.x 0 (.m q) ∧
      ∃ S, e.time - 1 ≤ S ∧ S < e.time - 1 + 1 / 20 ∧
        e.x 0 (.m q) = (4 / 5) * Real.exp (-(θ 0).ls q * (e.time - S))) →
    (∀ q ∉ L, e.aux 0 q = .ready ∧ RestBand (e.x 0 (.m q))) →
    (∀ q ∈ L, Real.exp (e.x 0 (.z q) + dose θ q) ≤ 7 / 2) →
    e.time + 21 ≤ rest → (∀ d ∈ e.pending, rest ≤ d.due) →
    ∃ u, Runs θ e u 0 ∧ RestState θ u ∧ u.time = rest ∧ u.pending = e.pending ∧
      (∀ q ∈ L, u.x 0 (.z q) = e.x 0 (.z q) + dose θ q) ∧
      (∀ q ∉ L, u.x 0 (.z q) = e.x 0 (.z q)) ∧ u.x 0 .b = e.x 0 .b

/-- **`native_batch_step`, assembled from the proved pieces and O1.** Every
batch (empty, one, two or three ports) of a rested cell ends at rest in
exactly one of the two branches. Side conditions beyond the target: the
summed gain is at most `64/5` (automatic for at most two ports and in the
tight box; obligation O2 otherwise) and the silent write stays under the
cap (`room`; obligation O3 removes it). -/
theorem native_batch_step_of_settle {θ ε level rest} {s : Snapshot 1} {L : List Port}
    {later : List (Delivery 1)} (settle : SettleWrite θ level)
    (box : @PhysicalBox 1 θ ε) (config : BatchConfig θ level) (state : RestState θ s)
    (recovery : 7 / 100 ≤ s.x 0 .b ∧ s.x 0 .b ≤ 1 / 10) (nd : L.Nodup)
    (queue : s.pending = batchQueue s.time L later)
    (wait : s.time + 22 ≤ rest) (laterDue : ∀ d ∈ later, rest ≤ d.due)
    (small : batchDrive s L.toFinset ≤ 64 / 5)
    (room : ∀ q ∈ L, Real.exp (s.x 0 (.z q) + dose θ q) ≤ 7 / 2) :
    BatchOutcome θ level s L.toFinset later rest := by
  by_cases fires : BatchFires s L.toFinset level
  · exact native_batch_step_fire_of_le box config state recovery nd queue wait laterDue small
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
      settle e L rest nd inv main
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
      rw [inL q hq', gains q, min_dose_of_room box (room q hq')]
    · intro q hq
      have hq' : q ∉ L := fun h => hq (List.mem_toFinset.mpr h)
      rw [outL q hq', gains q]

/-- In the tight box the only remaining premises are O1 and `room`. -/
theorem native_batch_step_of_settle_tight {θ ε level rest} {s : Snapshot 1} {L : List Port}
    {later : List (Delivery 1)} (settle : SettleWrite θ level)
    (box : @PhysicalBox 1 θ ε) (tight : ε = 3 / 1000) (config : BatchConfig θ level)
    (state : RestState θ s) (recovery : 7 / 100 ≤ s.x 0 .b ∧ s.x 0 .b ≤ 1 / 10)
    (nd : L.Nodup) (queue : s.pending = batchQueue s.time L later)
    (wait : s.time + 22 ≤ rest) (laterDue : ∀ d ∈ later, rest ≤ d.due)
    (room : ∀ q ∈ L, Real.exp (s.x 0 (.z q) + dose θ q) ≤ 7 / 2) :
    BatchOutcome θ level s L.toFinset later rest :=
  native_batch_step_of_settle settle box config state recovery nd queue wait laterDue
    (batchDrive_le_of_tight box tight state _) room

/-! For one port, O1 is the existing `silent_write_exists` composed with
the existing ERROR entry, which is why `native_batch_step_singleton` is
unconditional.

## 7. The full target from three named obligations

`NativeBatchStep` (no `room`, clipped write, no bound on `G_S`) follows
from O1 in clipped form and from O2. Proved below without `sorry`; the
obligations themselves are left open in `NativeBatchScaffold.lean`. -/

/-- **Obligations O1 + O3 (clipped multi-port settle-and-write).** As
`SettleWrite`, without `room`; each batch gain ends at its whole dose
clipped at the cap (`HybridClipping` semantics: `errorAct` switches off at
`z = log cap`). -/
def SettleWriteClipped (θ : Fin 1 → Parameters) (level : ℝ) : Prop :=
  ∀ (e : Snapshot 1) (L : List Port) (rest : ℝ), L.Nodup →
    ParameterPhysicalInvariant θ e → e.main 0 = .ready →
    (1 / 10 ≤ e.x 0 .q ∧ e.x 0 .q < level) → (∀ q, e.raw 0 q = none) →
    (∀ q ∈ L, e.aux 0 q = .silent ∧ (θ 0).thresholds.error q < e.x 0 (.m q) ∧
      ∃ S, e.time - 1 ≤ S ∧ S < e.time - 1 + 1 / 20 ∧
        e.x 0 (.m q) = (4 / 5) * Real.exp (-(θ 0).ls q * (e.time - S))) →
    (∀ q ∉ L, e.aux 0 q = .ready ∧ RestBand (e.x 0 (.m q))) →
    e.time + 21 ≤ rest → (∀ d ∈ e.pending, rest ≤ d.due) →
    ∃ u, Runs θ e u 0 ∧ RestState θ u ∧ u.time = rest ∧ u.pending = e.pending ∧
      (∀ q ∈ L, u.x 0 (.z q) = min (e.x 0 (.z q) + dose θ q) (Real.log ((θ 0).cap q))) ∧
      (∀ q ∉ L, u.x 0 (.z q) = e.x 0 (.z q)) ∧ u.x 0 .b = e.x 0 .b

/-- **Obligation O2 (early quiet in the wide box).** Every batch of a
rested cell stays below every admissible FIRE level for its first
`17/360` units. Discharged in Section 8 (`early_quiet`) with the damped
bound `response t ≤ a t e^{-t/2}`. -/
def EarlyQuiet : Prop :=
  ∀ {θ ε level} {s : Snapshot 1} (S : Finset Port), @PhysicalBox 1 θ ε → RestState θ s →
    19 / 20 ≤ level → ∀ t ∈ Icc s.time (s.time + 17 / 360),
      readyPulse (s.x 0 .q) (batchDrive s S) s.time t < level

/-- **`native_batch_step` from O1+O3 and O2.** -/
theorem native_batch_step_of_obligations
    (settle : ∀ {θ ε level}, @PhysicalBox 1 θ ε → BatchConfig θ level →
      SettleWriteClipped θ level)
    (early : EarlyQuiet) : NativeBatchStep := by
  intro θ ε level rest s L later box config state recovery nd queue wait laterDue
  by_cases fires : BatchFires s L.toFinset level
  · exact native_batch_step_fire box config state recovery nd queue (by linarith) laterDue
      (early _ box state config.fire.1) fires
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
      settle box config e L rest nd inv main
        ⟨by rw [charge]; exact pulseLow, by rw [charge]; exact silent _ ⟨by linarith, le_rfl⟩⟩
        raw
        (fun q hq => by
          obtain ⟨mode, above, S, h₁, h₂, value⟩ := busy q hq
          exact ⟨mode, above, S, by rw [date]; linarith, by rw [date]; linarith, value⟩)
        idle (by rw [date]; linarith) (by rw [pend]; exact laterDue)
    refine ⟨u, 0, run.append write, rested, uDate, by rw [uPend, pend], by rw [ub, b],
      Or.inr ⟨fires, rfl, ?_, ?_⟩⟩
    · intro q hq
      rw [inL q (List.mem_toFinset.mp hq), gains q]
    · intro q hq
      have hq' : q ∉ L := fun h => hq (List.mem_toFinset.mpr h)
      rw [outL q hq', gains q]

/-! ## 8. O2 discharged: early quiet for every batch in every box -/

/-- A second-order bound on the pulse response: `response t ≤ a t e^{-t/2}`. -/
theorem response_le_damped {t : ℝ} (_ht : 0 ≤ t) :
    response t ≤ a * t * Real.exp (-(1 / 2) * t) := by
  have ha := a_coarse_bounds
  have hd : 0 < a - 1 / 2 := by linarith
  have split : Real.exp (-a * t) = Real.exp (-(1 / 2) * t) * Real.exp (-(a - 1 / 2) * t) := by
    rw [← Real.exp_add]; ring_nf
  have one := Real.add_one_le_exp (-(a - 1 / 2) * t)
  have e₀ := Real.exp_pos (-(1 / 2) * t)
  have key : Real.exp (-(1 / 2) * t) - Real.exp (-a * t) ≤
      Real.exp (-(1 / 2) * t) * ((a - 1 / 2) * t) := by
    rw [split]
    nlinarith
  unfold response
  rw [div_mul_eq_mul_div, div_le_iff₀ hd]
  nlinarith [mul_le_mul_of_nonneg_left key (show 0 ≤ a by linarith)]

/-- Every batch of a rested cell, in either box, has summed gain at most
`66/5`. -/
theorem batchDrive_le_wide {θ ε} {s : Snapshot 1} (box : @PhysicalBox 1 θ ε)
    (state : RestState θ s) (S : Finset Port) : batchDrive s S ≤ 66 / 5 := by
  have each : ∀ p ∈ S, Real.exp (s.x 0 (.z p)) ≤ 22 / 5 := fun p _ => rest_gain_bound box state p
  have h := Finset.sum_le_card_nsmul S _ _ each
  have c : (S.card : ℝ) ≤ 3 := by
    have := Finset.card_le_univ S
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  simp only [nsmul_eq_mul] at h
  unfold batchDrive
  nlinarith

/-- **O2 holds.** Every batch of a rested cell, three ports at the cap of
the wide box included, stays below every admissible FIRE level for its
first `17/360` units, so every batch sensor is SILENT before any FIRE. -/
theorem early_quiet : EarlyQuiet := by
  intro θ ε level s S box state fire t ht
  have h₀ : 0 ≤ t - s.time := by linarith [ht.1]
  have h₁ : t - s.time ≤ 17 / 360 := by linarith [ht.2]
  set τ := t - s.time with hτ
  have G0 := batchDrive_nonneg s S
  have G1 := batchDrive_le_wide box state S
  have resp := response_le_damped h₀
  have respPos := response_nonnegative h₀
  have E := Real.exp_pos (-(1 / 2) * τ)
  have E1 : Real.exp (-(1 / 2) * τ) * (1 + τ / 2) ≤ 1 := by
    have := Real.add_one_le_exp ((1 / 2) * τ)
    have prod : Real.exp (-(1 / 2) * τ) * Real.exp ((1 / 2) * τ) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith
  have aU : a < 13862943616 / 10000000000 := KernelR.log_four_bounds.2
  have aL : 0 < a := by linarith [a_coarse_bounds.1]
  -- `τ e^{-τ/2} ≤ τ / (1 + τ/2) ≤ (17/360) / (1 + 17/720)`.
  have te : τ * Real.exp (-(1 / 2) * τ) ≤ (17 / 360) / (1 + 17 / 720) := by
    rw [le_div_iff₀ (by norm_num)]
    have : τ * Real.exp (-(1 / 2) * τ) * (1 + τ / 2) ≤ τ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h₁ (mul_nonneg E.le (by norm_num : (0:ℝ) ≤ 1 / 2))]
  have r : response τ ≤ a * ((17 / 360) / (1 + 17 / 720)) := by
    calc response τ ≤ a * τ * Real.exp (-(1 / 2) * τ) := resp
      _ = a * (τ * Real.exp (-(1 / 2) * τ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left te aL.le
  have r' : response τ ≤ 13862943616 / 10000000000 * ((17 / 360) / (1 + 17 / 720)) := by
    have := mul_le_mul_of_nonneg_right aU.le (show (0:ℝ) ≤ (17 / 360) / (1 + 17 / 720) by norm_num)
    linarith
  have drive := mul_le_mul G1 r' respPos (by norm_num)
  have drive' := mul_le_mul_of_nonneg_left r' G0
  have decay := decay_upper (show s.x 0 .q - 1 / 10 ≤ 1 / 10000 by linarith [state.charge.2])
    (by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) h₀
  dsimp only [readyPulse]
  rw [← hτ]
  nlinarith

/-- **`native_batch_step` from O1+O3 alone.** -/
theorem native_batch_step_of_settleClipped
    (settle : ∀ {θ ε level}, @PhysicalBox 1 θ ε → BatchConfig θ level →
      SettleWriteClipped θ level) : NativeBatchStep :=
  native_batch_step_of_obligations settle early_quiet

/-- **The FIRE branch of `native_batch_step`, unconditionally, for every
batch.** -/
theorem native_batch_step_fire_all {θ ε level rest} {s : Snapshot 1} {L : List Port}
    {later : List (Delivery 1)}
    (box : @PhysicalBox 1 θ ε) (config : BatchConfig θ level) (state : RestState θ s)
    (recovery : 7 / 100 ≤ s.x 0 .b ∧ s.x 0 .b ≤ 1 / 10) (nd : L.Nodup)
    (queue : s.pending = batchQueue s.time L later)
    (wait : s.time + 22 ≤ rest) (laterDue : ∀ d ∈ later, rest ≤ d.due)
    (fires : BatchFires s L.toFinset level) :
    BatchOutcome θ level s L.toFinset later rest :=
  native_batch_step_fire box config state recovery nd queue wait laterDue
    (early_quiet _ box state config.fire.1) fires

end RecursiveLearning.Native.Batch
