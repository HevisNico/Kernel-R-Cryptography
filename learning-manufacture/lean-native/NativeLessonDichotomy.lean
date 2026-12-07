import Training.NativeLesson
import Universal

/-! # M2: the dichotomy for the native lesson system

The discrete native lesson system of `Training/NativeLesson.lean` is a
deterministic `General.System`. This file instantiates both halves of the
dichotomy for it.

* **Structural half.** Lessons whose port sets are pairwise equal or disjoint
  (`NoCompetition`, the one-cell form of `OrderNecessity.Net.NoCompetition`)
  commute at every state (`commuteOn_of_noCompetition`), and the final state of
  every admissible order is the closed formula `formula C` of the curriculum
  `C` (`run_eq_formula`): port `p` of the unique lesson `S ∋ p` ends at
  `min (iterS S (count S C)) (K p)`, where `iterS S m` counts the silent
  presentations among the first `m` presentations of `S`.
* **Hard half.** A port that is not at its cap at birth and does not fire
  alone at birth is a moving lesson, so the system is OWF-complete in the
  sense of `Universal` (`owfComplete_of_silent_port`). For a certified native
  cell, a single port of initial gain `≤ 1` never fires alone
  (`native_owfComplete`).
* `native_dichotomy` packages both halves for the realised native cell, and
  `native_final_formula` combines the structural half with the native lesson
  run: without competition, *every* spaced native enumeration of the
  curriculum ends at the gains of `formula C`, whatever the order. -/

namespace RecursiveLearning.Native.Lesson
open KernelR.Hybrid Set RecursiveLearning.Native RecursiveLearning.Native.Batch

namespace LessonSys

variable {D : LessonSys}

/-- The fire decision of `S` reads only the counts on `S`. -/
def Local (D : LessonSys) : Prop :=
  ∀ (k k' : Counts) (S : Finset Port), (∀ p ∈ S, k p = k' p) → D.fire k S = D.fire k' S

/-- One-cell competition freedom: the lesson port sets of the curriculum are
pairwise equal or disjoint. -/
def NoCompetition (C : Multiset (Finset Port)) : Prop :=
  ∀ S ∈ C, ∀ T ∈ C, S = T ∨ Disjoint S T

theorem step_congr_on (hl : D.Local) {k k' : Counts} {S : Finset Port}
    (h : ∀ q ∈ S, k q = k' q) {p : Port} (hp : p ∈ S) : D.step k S p = D.step k' S p := by
  have f := hl k k' S h
  unfold step write
  rw [f]
  split_ifs <;> simp [h p hp]

/-- **Disjoint or equal lessons commute** at every state. -/
theorem step_comm (hl : D.Local) {S T : Finset Port} (h : S = T ∨ Disjoint S T) (k : Counts) :
    D.step (D.step k S) T = D.step (D.step k T) S := by
  rcases h with rfl | dj
  · rfl
  funext p
  by_cases pS : p ∈ S
  · have pT : p ∉ T := Finset.disjoint_left.1 dj pS
    rw [step_not_mem pT]
    exact (step_congr_on hl (fun q hq => (step_not_mem
      (Finset.disjoint_left.1 dj hq)).symm) pS)
  · rw [step_not_mem (S := S) pS]
    by_cases pT : p ∈ T
    · exact step_congr_on hl (fun q hq => step_not_mem
        (Finset.disjoint_right.1 dj hq)) pT
    · rw [step_not_mem pT, step_not_mem pT, step_not_mem pS]

/-- Instance of `General.CommuteOn`: no competition ⇒ the curriculum lessons
commute at every reachable state. -/
theorem commuteOn_of_noCompetition (hl : D.Local) {C : Multiset (Finset Port)}
    (nc : NoCompetition C) : D.sys.CommuteOn {x | x ∈ C} :=
  fun s _ a ha b hb => step_comm hl (nc a ha b hb) s

/-! ### The closed formula -/

variable (D) in
/-- The write count of a lesson `S` after `m` presentations, from zero: a
silent presentation adds one, a firing one adds nothing. -/
def iterS (S : Finset Port) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    if D.fire (fun p => min (iterS S m) (D.K p)) S then iterS S m else iterS S m + 1

open Classical in
variable (D) in
/-- **The closed formula of the final state** of a curriculum `C`. -/
noncomputable def formula (C : Multiset (Finset Port)) : Counts := fun p =>
  if h : ∃ S ∈ C, p ∈ S then min (D.iterS h.choose (C.count h.choose)) (D.K p) else 0

theorem formula_of_mem {C : Multiset (Finset Port)} (nc : NoCompetition C) {S : Finset Port}
    (hS : S ∈ C) {p : Port} (hp : p ∈ S) :
    D.formula C p = min (D.iterS S (C.count S)) (D.K p) := by
  have ex : ∃ S ∈ C, p ∈ S := ⟨S, hS, hp⟩
  unfold formula
  rw [dite_eq_left_of_eq_true (eq_true ex)]
  have e : ex.choose = S := by
    rcases nc _ ex.choose_spec.1 S hS with e | dj
    · exact e
    · exact absurd hp (Finset.disjoint_left.1 dj ex.choose_spec.2)
  rw [e]

theorem formula_of_not_mem {C : Multiset (Finset Port)} {p : Port}
    (h : ¬ ∃ S ∈ C, p ∈ S) : D.formula C p = 0 := by
  unfold formula; rw [dite_eq_right_of_eq_false (eq_false h)]

/-- The formula on the ports of a lesson `S` about to be presented. -/
theorem formula_on {l : List (Finset Port)} {S : Finset Port}
    (nc : NoCompetition ((l ++ [S] : List (Finset Port)) : Multiset (Finset Port)))
    {q : Port} (hq : q ∈ S) :
    D.formula (l : Multiset (Finset Port)) q =
      min (D.iterS S ((l : Multiset (Finset Port)).count S)) (D.K q) := by
  by_cases hS : S ∈ l
  · exact formula_of_mem (fun A hA B hB => nc A (by simp_all) B (by simp_all))
      (Multiset.mem_coe.2 hS) hq
  · have c0 : (l : Multiset (Finset Port)).count S = 0 :=
      Multiset.count_eq_zero.2 (by simpa using hS)
    rw [c0, formula_of_not_mem]
    · simp [iterS]
    · rintro ⟨T, hT, qT⟩
      rcases nc T (by simp_all) S (by simp) with rfl | dj
      · exact hS (Multiset.mem_coe.1 hT)
      · exact Finset.disjoint_left.1 dj qT hq

/-- **Closed formula, list form.** -/
theorem run_eq_formula_list (hl : D.Local) :
    ∀ l : List (Finset Port), NoCompetition (l : Multiset (Finset Port)) →
      D.sys.run l = D.formula (l : Multiset (Finset Port)) := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro _
    funext p
    rw [formula_of_not_mem (by simp)]
    rfl
  | append_singleton l S ih =>
    intro nc
    have ncl : NoCompetition (l : Multiset (Finset Port)) :=
      fun A hA B hB => nc A (by simp_all) B (by simp_all)
    have e1 : D.sys.run (l ++ [S]) = D.step (D.sys.run l) S := by
      simp [General.System.run, General.System.runFrom_append]; rfl
    rw [e1, ih ncl]
    set j := D.iterS S ((l : Multiset (Finset Port)).count S) with hj
    have on : ∀ q ∈ S, D.formula (l : Multiset (Finset Port)) q =
        (fun p => min j (D.K p)) q := fun q hq => formula_on nc hq
    have fe := hl _ _ S on
    have cS : ((l ++ [S] : List (Finset Port)) : Multiset (Finset Port)).count S =
        (l : Multiset (Finset Port)).count S + 1 := by
      simp [List.count_append]
    funext p
    by_cases hp : p ∈ S
    · rw [formula_of_mem nc (by simp) hp, cS]
      simp only [iterS, ← hj]
      unfold step write
      rw [fe]
      split_ifs with hf
      · exact on p hp
      · simp only [hp, ↓reduceIte, on p hp]; omega
    · rw [step_not_mem hp]
      by_cases ex : ∃ T ∈ (l : Multiset (Finset Port)), p ∈ T
      · obtain ⟨T, hT, pT⟩ := ex
        have TS : T ≠ S := fun e => hp (e ▸ pT)
        rw [formula_of_mem ncl hT pT, formula_of_mem nc (by simp_all) pT]
        have c0 : List.count T [S] = 0 := List.count_eq_zero.2 (by simpa using TS)
        congr 2
        simp [List.count_append, c0]
      · rw [formula_of_not_mem ex, formula_of_not_mem]
        rintro ⟨T, hT, pT⟩
        have : T ∈ l ∨ T = S := by simpa using hT
        rcases this with h | rfl
        · exact ex ⟨T, Multiset.mem_coe.2 h, pT⟩
        · exact hp pT

/-- **Closed formula.** Without competition, every admissible order of the
curriculum `C` ends at `formula C`. -/
theorem run_eq_formula (hl : D.Local) {C : Multiset (Finset Port)} (nc : NoCompetition C)
    {h : List (Finset Port)} (ah : General.System.Admissible C h) :
    D.sys.run h = D.formula C := by
  have := run_eq_formula_list hl h (by rw [ah]; exact nc)
  rwa [ah] at this

/-! ### The hard half -/

/-- **A moving lesson.** A port below its cap count that does not fire alone
at birth moves the birth state, so the system is OWF-complete. -/
theorem owfComplete_of_silent_port {p : Port} (hK : 0 < D.K p)
    (silent : D.fire (fun _ => 0) {p} = false) : Universal.OWFComplete D.sys := by
  refine Universal.owfComplete_of_moves ⟨fun _ => 0, .init, {p}, fun e => ?_⟩
  have := congrFun e p
  change D.step (fun _ => 0) {p} p = 0 at this
  rw [step_silent silent] at this
  simp [write] at this
  omega

end LessonSys

/-! ## The native cell -/

/-- The score-threshold predicate reads only the lesson's counts. -/
theorem scoreFire_local (c : Grid) (thr : ℝ) : (c.sys (c.scoreFire thr)).Local := by
  intro k k' S h
  simp only [Grid.sys, Grid.scoreFire, Grid.score_congr h]

/-- In a certified native cell, a port whose birth gain is `≤ 1` does not fire
alone at birth: `1/10 + 1·response 1 ≤ 1/10 + 16/25 < 19/20 ≤ level`. -/
theorem native_birth_silent {θ : Fin 1 → Parameters} {level : ℝ} (config : BatchConfig θ level)
    {z0 : Port → ℝ} {K : Port → ℕ} {fire : Counts → Finset Port → Bool}
    (cert : Certified (gridOf θ z0 K) level fire) {p : Port} (small : Real.exp (z0 p) ≤ 1) :
    fire (fun _ => 0) {p} = false := by
  by_contra h
  have h' : fire (fun _ => 0) {p} = true := by simpa using h
  have := (cert _ (fun _ => Nat.zero_le _) {p}).1 h'
  have sc : (gridOf θ z0 K).score (fun _ => 0) {p} ≤ 1 := by
    simp only [Grid.score, Finset.sum_singleton]
    refine le_trans (Real.exp_le_exp.2 ?_) small
    simp only [Grid.z, CharP.cast_eq_zero, zero_mul, add_zero]
    exact min_le_left _ _
  have R1 := response_uniform_upper (show (0 : ℝ) ≤ 1 by norm_num)
  have R0 := response_one_pos
  have sc0 := Grid.score_nonneg (c := gridOf θ z0 K) (fun _ => 0) {p}
  have : (gridOf θ z0 K).score (fun _ => 0) {p} * response 1 ≤ 16 / 25 := by nlinarith
  linarith [config.fire.1]

/-- **The hard half applies to the native cell.** A certified native cell with
one port of birth gain `≤ 1` below its cap count realises an OWF-complete
system. -/
theorem native_owfComplete {θ : Fin 1 → Parameters} {level : ℝ} (config : BatchConfig θ level)
    {z0 : Port → ℝ} {K : Port → ℕ} {fire : Counts → Finset Port → Bool}
    (cert : Certified (gridOf θ z0 K) level fire) {p : Port} (hK : 0 < K p)
    (small : Real.exp (z0 p) ≤ 1) :
    Universal.OWFComplete ((gridOf θ z0 K).sys fire).sys :=
  LessonSys.owfComplete_of_silent_port (D := (gridOf θ z0 K).sys fire) hK
    (native_birth_silent config cert small)

/-- **The dichotomy for the native lesson system** (score-threshold firing at
the realised level, grid margin). (A) Without competition: commutation on
reachable states, predictability, every admissible order a path, and the
final state is `formula C`. (B) OWF-completeness (one port of birth gain `≤ 1`
below its cap count), and the full clause (B) of
`Universal.dichotomy_all_systems` for every race. -/
theorem native_dichotomy {θ : Fin 1 → Parameters} {level : ℝ} (config : BatchConfig θ level)
    {z0 : Port → ℝ} {K : Port → ℕ} (margin : GridMargin (gridOf θ z0 K) level)
    {p : Port} (hK : 0 < K p) (small : Real.exp (z0 p) ≤ 1) (C : Multiset (Finset Port)) :
    let T := ((gridOf θ z0 K).sys ((gridOf θ z0 K).scoreFire (thrOf level))).sys
    (LessonSys.NoCompetition C →
      T.CommuteOn {x | x ∈ C} ∧ T.Predictable C ∧
      (∀ h h', General.System.Admissible C h → General.System.Admissible C h' →
        h' ∈ T.Paths C (T.run h)) ∧
      ∀ h, General.System.Admissible C h →
        T.run h = ((gridOf θ z0 K).sys ((gridOf θ z0 K).scoreFire (thrOf level))).formula C) ∧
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
                {l | l ∈ (Finset.univ : Finset (Universal.Rail (n + G) m)).val}) := by
  intro T
  have cert := certified_of_margin margin
  have hl := scoreFire_local (gridOf θ z0 K) (thrOf level)
  have D := Universal.dichotomy_all_systems T C
  refine ⟨fun nc => ?_, native_owfComplete config cert hK small, D.2.1⟩
  have hc := LessonSys.commuteOn_of_noCompetition hl nc
  exact ⟨hc, (D.1 hc).1, (D.1 hc).2, fun h ah => LessonSys.run_eq_formula hl nc ah⟩

/-- **No competition, natively: the final gains are a formula of the
curriculum.** Every spaced native enumeration of a competition-free
curriculum `C`, from the grid origin, ends at rest with the gains of
`formula C`, whatever the order of the lessons. -/
theorem native_final_formula {θ ε level} {z0 : Port → ℝ} {K : Port → ℕ}
    {fire : Counts → Finset Port → Bool}
    (box : @PhysicalBox 1 θ ε) (config : BatchConfig θ level)
    (capCount : ∀ p, Real.log ((θ 0).cap p) ≤ z0 p + K p * dose θ p)
    (cert : Certified (gridOf θ z0 K) level fire) (hl : ((gridOf θ z0 K).sys fire).Local)
    {C : Multiset (Finset Port)} (nc : LessonSys.NoCompetition C)
    {sched : List (ℝ × Finset Port)} (adm : General.System.Admissible C (sched.map Prod.snd))
    {e : ℝ} {s : Snapshot 1}
    (state : RestState θ s) (recovery : 7 / 100 ≤ s.x 0 .b ∧ s.x 0 .b ≤ 1 / 10)
    (origin : Corr (gridOf θ z0 K) s (fun _ => 0))
    (sp : Spaced sched e) (time : s.time = nextTime sched e) (pend : s.pending = queueOf sched) :
    ∃ u n, Runs θ s u n ∧ RestState θ u ∧ u.time = e ∧ u.pending = [] ∧
      u.x 0 .b = s.x 0 .b ∧ Corr (gridOf θ z0 K) u (((gridOf θ z0 K).sys fire).formula C) := by
  obtain ⟨u, n, run, rested, date, pend', b, corr⟩ :=
    native_lesson_history box config capCount cert state recovery origin sp time pend
  rw [LessonSys.run_eq_formula hl nc adm] at corr
  exact ⟨u, n, run, rested, date, pend', b, corr⟩

end RecursiveLearning.Native.Lesson
