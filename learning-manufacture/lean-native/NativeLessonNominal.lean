import Training.NativeLessonNet

/-! # M2: the nominal design and the statement `T2BoxMargin`

The design: birth gains `(3/10, 6/5, 3/10)` (`nominalGain`) and cap counts
`(5, 3, 5)`. The fire predicate `nominalFire` is score-threshold firing on the
nominal grid: dose `3/5`, cap `4`, FIRE level `1`.

`T2BoxMargin` states that *every* device of the ±0.3 % box certifies the same
nominal fire predicate, and has the certified cap counts
`log cap_p ≤ z0_p + K_p·dose_p`. It covers realised caps, ERROR thresholds
(hence doses), birth gains and FIRE level, each within ±0.3 %.

It is **proved** as `t2BoxMargin` in `Training/NativeLessonT2.lean`, by a
certified interval check. This file holds only the definitions and the
consequences proved from the statement taken as a hypothesis
(`box_realises_nominal_of_t2`, `nominal_dichotomy_of_t2`). The unconditional
versions `box_realises_nominal` and `nominal_dichotomy` are in the T2 file. -/

namespace RecursiveLearning.Native.Lesson
open KernelR.Hybrid Set RecursiveLearning.Native RecursiveLearning.Native.Batch

/-- Certified cap counts of the nominal design. -/
def nominalK (p : Port) : ℕ := if p = 1 then 3 else 5

/-- The nominal grid: birth gains `(3/10, 6/5, 3/10)`, dose `3/5`, cap `4`. -/
noncomputable def nominalGrid : Grid :=
  ⟨fun p => Real.log (nominalGain p), fun _ => 3 / 5, fun _ => Real.log 4, nominalK⟩

/-- The nominal fire predicate: score threshold at FIRE level `1`. -/
noncomputable def nominalFire : Counts → Finset Port → Bool :=
  nominalGrid.scoreFire (thrOf 1)

/-- The device-independent discrete system of the nominal design. -/
noncomputable def nominalSys : LessonSys := ⟨nominalK, nominalFire⟩

/-- **The T2 statement** (proved as `t2BoxMargin`). Every device of the ±0.3 % box, with birth
gains within ±0.3 % of nominal, has certified cap counts `nominalK` and
certifies the nominal fire predicate. -/
def T2BoxMargin : Prop :=
  ∀ (θ : Fin 1 → Parameters) (level : ℝ) (z0 : Port → ℝ),
    @PhysicalBox 1 θ (3 / 1000) → BatchConfig θ level →
    InRelativeBox (3 / 1000) 1 level →
    (∀ p, InRelativeBox (3 / 1000) (2 / 25) ((θ 0).thresholds.error p) ∧
      InRelativeBox (3 / 1000) (1 / 200) ((θ 0).thresholds.auxReady p)) →
    (∀ p, InRelativeBox (3 / 1000) (nominalGain p) (Real.exp (z0 p))) →
    (∀ p, Real.log ((θ 0).cap p) ≤ z0 p + nominalK p * dose θ p) ∧
      Certified (gridOf θ z0 nominalK) level nominalFire

theorem nominalSys_eq {θ : Fin 1 → Parameters} {z0 : Port → ℝ} :
    (gridOf θ z0 nominalK).sys nominalFire = nominalSys := rfl

/-- **Conditional on T2: every device of the box realises the same discrete
system.** A spaced schedule delivered to any device of the ±0.3 % box, from the
grid origin, ends at rest with the gains of `nominalSys.sys.run` of the lesson
list, after `nominalSys.firesAlong` FIREs, with `b` unchanged. -/
theorem box_realises_nominal_of_t2 (t2 : T2BoxMargin) {θ : Fin 1 → Parameters} {level : ℝ}
    {z0 : Port → ℝ} (box : @PhysicalBox 1 θ (3 / 1000)) (config : BatchConfig θ level)
    (lv : InRelativeBox (3 / 1000) 1 level)
    (thr : ∀ p, InRelativeBox (3 / 1000) (2 / 25) ((θ 0).thresholds.error p) ∧
      InRelativeBox (3 / 1000) (1 / 200) ((θ 0).thresholds.auxReady p))
    (gains : ∀ p, InRelativeBox (3 / 1000) (nominalGain p) (Real.exp (z0 p)))
    {sched : List (ℝ × Finset Port)} {e : ℝ} {s : Snapshot 1}
    (state : RestState θ s) (recovery : 7 / 100 ≤ s.x 0 .b ∧ s.x 0 .b ≤ 1 / 10)
    (origin : Corr (gridOf θ z0 nominalK) s (fun _ => 0))
    (sp : Spaced sched e) (time : s.time = nextTime sched e) (pend : s.pending = queueOf sched) :
    ∃ u, Runs θ s u (nominalSys.firesAlong (fun _ => 0) (sched.map Prod.snd)) ∧
      RestState θ u ∧ u.time = e ∧ u.pending = [] ∧ u.x 0 .b = s.x 0 .b ∧
      Corr (gridOf θ z0 nominalK) u (nominalSys.sys.run (sched.map Prod.snd)) := by
  obtain ⟨capCount, cert⟩ := t2 θ level z0 box config lv thr gains
  exact native_lesson_run box config capCount cert sched e s _ state recovery origin
    (fun _ => Nat.zero_le _) sp time pend

/-- The nominal fire predicate reads only the lesson's counts. -/
theorem nominalSys_local : nominalSys.Local := scoreFire_local nominalGrid (thrOf 1)

/-- **The dichotomy for the nominal native system.** (A) is unconditional:
without competition, every admissible order ends at `nominalSys.formula C`.
(B) holds conditionally on T2, through any one device of the box:
`nominalSys` is OWF-complete, because port 0 (birth gain `3/10 ≤ 1`, cap count 5)
does not fire alone at birth. -/
theorem nominal_dichotomy_of_t2 (C : Multiset (Finset Port)) :
    (LessonSys.NoCompetition C → ∀ h, General.System.Admissible C h →
      nominalSys.sys.run h = nominalSys.formula C) ∧
    (T2BoxMargin → ∀ (θ : Fin 1 → Parameters) (level : ℝ) (z0 : Port → ℝ),
      @PhysicalBox 1 θ (3 / 1000) → BatchConfig θ level →
      InRelativeBox (3 / 1000) 1 level →
      (∀ p, InRelativeBox (3 / 1000) (2 / 25) ((θ 0).thresholds.error p) ∧
        InRelativeBox (3 / 1000) (1 / 200) ((θ 0).thresholds.auxReady p)) →
      (∀ p, InRelativeBox (3 / 1000) (nominalGain p) (Real.exp (z0 p))) →
      Universal.OWFComplete nominalSys.sys) := by
  refine ⟨fun nc h ah => LessonSys.run_eq_formula nominalSys_local nc ah, ?_⟩
  intro t2 θ level z0 box config lv thr gains
  obtain ⟨-, cert⟩ := t2 θ level z0 box config lv thr gains
  have small : Real.exp (z0 0) ≤ 1 := by
    have := (gains 0).2
    simp only [nominalGain] at this
    norm_num at this
    linarith
  exact native_owfComplete config cert (p := 0) (by decide) small

end RecursiveLearning.Native.Lesson
