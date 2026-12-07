import Training.NativeLessonDichotomy

/-! # M2 per device: every fabrication point realises its own lesson system

The nominal results (`Training/NativeLessonT2.lean`) need the ±0.3 % box, so
that one discrete system serves every device. This file drops the box for the
*discrete* side. A device has realised parameters `θ`, FIRE level `level` and
birth log-gains `z0`. Its **own** lesson system `ownSys θ z0 level` is built
from three ingredients:
- its own grid `gridOf θ z0 (ownK θ z0)`;
- its own cap counts `ownK θ z0 p = ⌈(log cap_p − z0_p)/dose_p⌉₊`, which
  satisfy the cap-count hypothesis by construction (`ownK_capCount`);
- its own threshold `thrOf level`.

**The only device-specific hypothesis is `OwnMargin`.** It asks for a relative
margin ≥ 1/8000 between the device's own bounded grid scores and its own
threshold.

**What stays box-dependent** is M1's hypotheses, used through
`native_batch_step` and its uniqueness:
- `PhysicalBox θ ε` with `ε ∈ {3/1000, 1/10}`, i.e. realised caps, MARK,
  SILENT and ERROR rates and input gains each within the box;
- `BatchConfig θ level`: FIRE level in `[19/20, 21/20]`, ERROR entry in
  `[0.07, 0.08]`, exit in `[0.005, entry)`, other thresholds nominal;
- rest state, `b ∈ [0.07, 0.10]`, lesson spacing ≥ 24, same-date batches.

None of them involves the grid or the margin. -/

namespace RecursiveLearning.Native.Lesson
open KernelR.Hybrid Set RecursiveLearning.Native RecursiveLearning.Native.Batch

/-- The device's own certified cap counts. -/
noncomputable def ownK (θ : Fin 1 → Parameters) (z0 : Port → ℝ) (p : Port) : ℕ :=
  ⌈(Real.log ((θ 0).cap p) - z0 p) / dose θ p⌉₊

/-- The device's own discrete lesson system. -/
noncomputable def ownSys (θ : Fin 1 → Parameters) (z0 : Port → ℝ) (level : ℝ) : LessonSys :=
  (gridOf θ z0 (ownK θ z0)).sys ((gridOf θ z0 (ownK θ z0)).scoreFire (thrOf level))

/-- The device's own relative margin (≥ 1/8000) between its bounded grid scores
and its own threshold. -/
def OwnMargin (θ : Fin 1 → Parameters) (z0 : Port → ℝ) (level : ℝ) : Prop :=
  ∀ k : Counts, (∀ p, k p ≤ ownK θ z0 p) → ∀ S : Finset Port,
    thrOf level ≤ (gridOf θ z0 (ownK θ z0)).score k S ∨
      (gridOf θ z0 (ownK θ z0)).score k S ≤ (1 - 1 / 8000) * thrOf level

theorem ownK_capCount {θ : Fin 1 → Parameters} {level : ℝ} (config : BatchConfig θ level)
    (z0 : Port → ℝ) (p : Port) :
    Real.log ((θ 0).cap p) ≤ z0 p + ownK θ z0 p * dose θ p := by
  have d := dose_pos config p
  have c := Nat.le_ceil ((Real.log ((θ 0).cap p) - z0 p) / dose θ p)
  rw [div_le_iff₀ d] at c
  unfold ownK
  linarith

theorem ownK_pos {θ : Fin 1 → Parameters} {ε level : ℝ} (box : @PhysicalBox 1 θ ε)
    (config : BatchConfig θ level) {z0 : Port → ℝ} {p : Port} (small : Real.exp (z0 p) ≤ 1) :
    0 < ownK θ z0 p := by
  have z : z0 p ≤ 0 := by
    have := Real.exp_le_one_iff.1 small; exact this
  have capLow : 1 < (θ 0).cap p := by
    have c4 := (box.2 0 p).1.1
    have eb := box.epsilon_bounds.2
    change 4 * (1 - ε) ≤ (θ 0).cap p at c4
    linarith
  have lc := Real.log_pos capLow
  unfold ownK
  exact Nat.ceil_pos.2 (div_pos (by linarith) (dose_pos config p))

/-- **Every device realises its own lesson system.** A device in either box and
in the M1 regime, with its own margin, executes every spaced schedule from rest
as its own discrete system, born at its own present gains:
- **existence**: it ends at rest at the end date with an empty queue, `b`
  unchanged, gains at `(ownSys …).sys.run` of the lesson list, after
  `firesAlong` FIREs;
- **uniqueness**: every execution complete through the end date ends there,
  with the same number of FIREs. -/
theorem device_realises_own_system {θ ε level} (box : @PhysicalBox 1 θ ε)
    (config : BatchConfig θ level)
    {sched : List (ℝ × Finset Port)} {e : ℝ} {s : Snapshot 1}
    (margin : OwnMargin θ (fun p => s.x 0 (.z p)) level)
    (state : RestState θ s) (recovery : 7 / 100 ≤ s.x 0 .b ∧ s.x 0 .b ≤ 1 / 10)
    (sp : Spaced sched e) (time : s.time = nextTime sched e) (pend : s.pending = queueOf sched) :
    let z0 := fun p => s.x 0 (.z p)
    (∃ u, Runs θ s u ((ownSys θ z0 level).firesAlong (fun _ => 0) (sched.map Prod.snd)) ∧
      RestState θ u ∧ u.time = e ∧ u.pending = [] ∧ u.x 0 .b = s.x 0 .b ∧
      Corr (gridOf θ z0 (ownK θ z0)) u ((ownSys θ z0 level).sys.run (sched.map Prod.snd))) ∧
    (∀ {v : Snapshot 1} (other : ParameterExecution θ (fun _ _ => []) s v),
      ParameterCompleteThrough other e →
      RestState θ v ∧ v.pending = [] ∧ v.x 0 .b = s.x 0 .b ∧
        Corr (gridOf θ z0 (ownK θ z0)) v ((ownSys θ z0 level).sys.run (sched.map Prod.snd)) ∧
        other.emissions.length =
          (ownSys θ z0 level).firesAlong (fun _ => 0) (sched.map Prod.snd)) := by
  intro z0
  have cert := certified_of_relMargin (c := gridOf θ z0 (ownK θ z0)) config.fire.1 margin
  have capCount := ownK_capCount config z0
  have origin := corr_origin state (ownK θ z0)
  refine ⟨native_lesson_run box config capCount cert sched e s _ state recovery origin
      (fun _ => Nat.zero_le _) sp time pend, fun other complete => ?_⟩
  exact native_lesson_run_unique box config capCount cert state recovery origin
    (fun _ => Nat.zero_le _) sp time pend other complete

/-- **The dichotomy for every device.** `native_dichotomy` for the device's own
system. It needs its own margin and one port of birth gain `≤ 1`:
- **(A)** no competition gives commutation, predictability, every admissible
  order a path, and the final state `(ownSys …).formula C`;
- **(B)** OWF-completeness, and the full race clause of
  `Universal.dichotomy_all_systems`. -/
theorem device_dichotomy {θ ε level} (box : @PhysicalBox 1 θ ε)
    (config : BatchConfig θ level) {z0 : Port → ℝ} (margin : OwnMargin θ z0 level)
    {p : Port} (small : Real.exp (z0 p) ≤ 1) (C : Multiset (Finset Port)) :
    let T := (ownSys θ z0 level).sys
    (LessonSys.NoCompetition C →
      T.CommuteOn {x | x ∈ C} ∧ T.Predictable C ∧
      (∀ h h', General.System.Admissible C h → General.System.Admissible C h' →
        h' ∈ T.Paths C (T.run h)) ∧
      ∀ h, General.System.Admissible C h → T.run h = (ownSys θ z0 level).formula C) ∧
    Universal.OWFComplete T ∧
    (Universal.Race T → Universal.OWFComplete T ∧
      ∀ (n G m : ℕ) (Cc : HardHalf.Circuit n G m), ∃ s₀, T.Reach Set.univ s₀ ∧
        ∃ W : Universal.Wiring Counts (Finset Port) (Universal.Rail (n + G) m)
            (Universal.Rail (n + G) m), W.Local 6 ∧
          ∃ E : Universal.Embedding (W.sys T s₀)
              (General.System.Admissible (Finset.univ : Finset (Universal.Rail (n + G) m)).val)
              Cc,
            E.Transfers ∧ (∀ y x, (∃ h, E.Key y h ∧ E.ex h = x) ↔ Cc.eval x = y) ∧
            ∀ x x', Cc.eval x ≠ Cc.eval x' →
              ¬ (W.sys T s₀).CommuteOn
                {l | l ∈ (Finset.univ : Finset (Universal.Rail (n + G) m)).val}) :=
  native_dichotomy config (margin_of_relative (c := gridOf θ z0 (ownK θ z0)) config.fire.1 margin)
    (ownK_pos box config small) small C

/-- **Per device, natively.** Without competition, every spaced native
enumeration of `C` drives the device, from its present rest state, to the gains
of its own `formula C`, whatever the order. -/
theorem device_final_formula {θ ε level} (box : @PhysicalBox 1 θ ε)
    (config : BatchConfig θ level) {s : Snapshot 1}
    (margin : OwnMargin θ (fun p => s.x 0 (.z p)) level)
    {C : Multiset (Finset Port)} (nc : LessonSys.NoCompetition C)
    {sched : List (ℝ × Finset Port)} (adm : General.System.Admissible C (sched.map Prod.snd))
    {e : ℝ} (state : RestState θ s) (recovery : 7 / 100 ≤ s.x 0 .b ∧ s.x 0 .b ≤ 1 / 10)
    (sp : Spaced sched e) (time : s.time = nextTime sched e) (pend : s.pending = queueOf sched) :
    ∃ u n, Runs θ s u n ∧ RestState θ u ∧ u.time = e ∧ u.pending = [] ∧
      u.x 0 .b = s.x 0 .b ∧
      Corr (gridOf θ (fun p => s.x 0 (.z p)) (ownK θ (fun p => s.x 0 (.z p)))) u
        ((ownSys θ (fun p => s.x 0 (.z p)) level).formula C) :=
  native_final_formula box config (ownK_capCount config _)
    (certified_of_relMargin
      (c := gridOf θ (fun p => s.x 0 (.z p)) (ownK θ (fun p => s.x 0 (.z p)))) config.fire.1
      margin) (scoreFire_local _ _) nc adm state recovery
    (corr_origin state _) sp time pend

end RecursiveLearning.Native.Lesson
