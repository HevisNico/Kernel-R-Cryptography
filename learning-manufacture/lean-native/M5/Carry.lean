import M4.Network

/-! # M5: the real device carries its state from one lesson to the next

M4 (`Realisation.Phys`) starts every lesson from the canonical rest state `restSnap` (recovery
`b = 2/25`). The real device does not: it starts each lesson from the state in which the previous
lesson left it. This file gives the **carried** execution of a `Realisation` and its composition
theorem.

* `restOf w i T P`: cell `i` of a network snapshot `w`, read as a single cell at rest (READY,
  every sensor READY, no raw pulse), at date `T`, with queue `P`. `nextFrom_eq` proves that this is
  exactly the end state of cell `i` of the canonical complete execution of the lesson (every
  coordinate `x`, in particular the gains `z` and the recovery `b`, and every mode).
* `startFrom σ L T`: the lesson `L` starts at date `T` from the carried cells `σ`, each cell's
  queue holding the lesson's line pulses.
* `endFrom`, `nextFrom`: the end of a complete execution of the lesson through `T + span` and
  the carried cells after it. `runFrom` iterates this along a list of lessons.
* `step_from` (composition, carried): if every cell, started from its carried state and fed by
  cells that follow `Spec`, has a run to rest at `T + span` following `Spec` and satisfying
  `Final`, then every carried cell after the lesson is such an end state and satisfies `Final`.
* `run_inv`: an invariant on (carried cells, counts) that one lesson preserves (with the counts
  moving by the synchronous `Net` step) holds along every history over which the steps are
  allowed.

**Dates.** Each lesson runs on `[T, T + span]` in its own clock: `startFrom σ L T` re-dates the
carried cells to `T`. A carried cell is at rest with no raw pulse and an empty queue (`nextFrom`
is built that way, and `nextFrom_eq` shows it is the true end state), so its future depends on the
date only through the queue it is given. The re-dating keeps every coordinate and every mode:
nothing is reset. -/

namespace OrderNecessity.M5

open Finset KernelR.Hybrid RecursiveLearning.Native RecursiveLearning.Native.Lesson
  RecursiveLearning.Native.M4 RecursiveLearning.Native.Batch OrderNecessity.M4

set_option linter.unusedSectionVars false

variable {n : ℕ} {Q Line : Type} [Fintype Q] [DecidableEq Q] [DecidableEq Line]

/-- Cell `i` of a network snapshot `w`, read as a single cell at rest at date `T` with queue `P`. -/
noncomputable def restOf (w : Snapshot n) (i : Fin n) (T : ℝ) (P : List (Delivery 1)) :
    Snapshot 1 where
  time := T
  x := fun _ c => w.x i c
  main := fun _ => .ready
  aux := fun _ _ => .ready
  raw := fun _ _ => none
  pending := P

/-- A single-cell snapshot at rest is determined by its date, its coordinates and its queue. -/
theorem snap_eq_of_rest {θ : Fin 1 → Parameters} {u v : Snapshot 1} (hu : RestState θ u)
    (hv : RestState θ v) (ht : u.time = v.time) (hx : ∀ c, u.x 0 c = v.x 0 c)
    (hp : u.pending = v.pending) : u = v := by
  obtain ⟨tu, xu, mu, au, ru, pu⟩ := u
  obtain ⟨tv, xv, mv, av, rv, pv⟩ := v
  simp only at ht hp hx
  have hmu := hu.main; have hau := hu.aux; have hru := hu.raw
  have hmv := hv.main; have hav := hv.aux; have hrv := hv.raw
  simp only at hmu hau hru hmv hav hrv
  subst ht hp
  have ex : xu = xv := by
    funext i c; rw [Subsingleton.elim i 0]; exact hx c
  have em : mu = mv := by
    funext i; rw [Subsingleton.elim i 0, hmu, hmv]
  have ea : au = av := by
    funext i q; rw [Subsingleton.elim i 0, hau q, hav q]
  have er : ru = rv := by
    funext i q; rw [Subsingleton.elim i 0, hru q, hrv q]
  subst ex em ea er
  rfl

end OrderNecessity.M5

namespace OrderNecessity.M4

open Finset KernelR.Hybrid RecursiveLearning.Native RecursiveLearning.Native.Lesson
  RecursiveLearning.Native.M4 RecursiveLearning.Native.Batch OrderNecessity.M5

set_option linter.unusedSectionVars false

variable {n : ℕ} {Q Line : Type} [Fintype Q] [DecidableEq Q] [DecidableEq Line]
variable {N : Net n Q Line}

namespace Realisation

variable (R : Realisation N)

/-- The lesson `L` starts at date `T` from the carried cells `σ`: same coordinates and modes,
the queue holding the lesson's line pulses. -/
noncomputable def startFrom (σ : Fin n → Snapshot 1) (L : Lesson Line) (T : ℝ) (c : Fin n) :
    Snapshot 1 :=
  { σ c with time := T, pending := R.lineQueue L T c }

open Classical in
/-- The end of a complete execution of the lesson through `T + span`, from the carried cells. -/
noncomputable def endFrom (σ : Fin n → Snapshot 1) (L : Lesson Line) (T span : ℝ) : Snapshot n :=
  if h : ∃ (w : Snapshot n) (ex : ParameterExecution (familyParameters R.θ) R.route
      (Snapshot.family T (R.startFrom σ L T)) w), ParameterCompleteThrough ex (T + span)
  then h.choose else Snapshot.family T (R.startFrom σ L T)

/-- The carried cells after the lesson. -/
noncomputable def nextFrom (σ : Fin n → Snapshot 1) (L : Lesson Line) (T span : ℝ) :
    Fin n → Snapshot 1 :=
  fun c => restOf (R.endFrom σ L T span) c (T + span) []

/-- The real device along a list of lessons, from the carried cells `σ`; every lesson runs on
`[T, T + span]`. -/
noncomputable def runFrom (T span : ℝ) : (Fin n → Snapshot 1) → List (Lesson Line) →
    (Fin n → Snapshot 1)
  | σ, [] => σ
  | σ, L :: t => runFrom T span (R.nextFrom σ L T span) t

/-- Counts read from carried cells: `0` at the birth level, `1` above it. -/
noncomputable def readOf (σ : Fin n → Snapshot 1) : State Q := fun p =>
  readK ((σ (N.owner p)).x 0 (.z (R.slot p))) (R.z0 (N.owner p) (R.slot p))

theorem startFrom_rest {σ : Fin n → Snapshot 1} {L : Lesson Line} {T : ℝ} {c : Fin n}
    (h : RestState (R.θ c) (σ c)) : RestState (R.θ c) (R.startFrom σ L T c) :=
  ⟨h.main, h.aux, h.raw, h.charge, h.sensors, h.recovery, h.energy, h.caps⟩

/-- **Composition of one lesson, from carried cells.** Every cell after the lesson is the end
state of its own run (which satisfies `Final`), and these runs are those of the canonical
complete execution. -/
theorem step_from (pos : 0 < n) {T span : ℝ} {σ : Fin n → Snapshot 1} {L : Lesson Line}
    (delay_pos : ∀ p u, N.src p = .cell u → 0 < R.delay p)
    (box : ∀ c, @PhysicalBox 1 (R.θ c) (3 / 1000)) (config : ∀ c, BatchConfig (R.θ c) (R.level c))
    (rest : ∀ c, RestState (R.θ c) (σ c))
    (Spec : Fin n → (Fin n → List ℝ) → Prop) (Final : Fin n → Snapshot 1 → Prop)
    (past : ∀ (j : Fin n) (dates dates' : Fin n → List ℝ),
      (∀ i, i ≤ j → dates i = dates' i) → Spec j dates → Spec j dates')
    (cellRun : ∀ (dates : Fin n → List ℝ) (j : Fin n), (∀ i, i < j → Spec i dates) →
      ∃ (P : List (Delivery 1)) (u : Snapshot 1) (out : List ℝ) (count : ℕ),
        (P : Multiset (Delivery 1)) =
          ((R.startFrom σ L T j).pending : Multiset (Delivery 1)) + incoming R.route dates j ∧
        Reach (R.θ j) (requeued (R.startFrom σ L T j) P) u out count ∧
        RestState (R.θ j) u ∧ u.time = T + span ∧ u.pending = [] ∧
        Spec j (Function.update dates j out) ∧ Final j u) :
    ∀ c, Final c (R.nextFrom σ L T span c) ∧ RestState (R.θ c) (R.nextFrom σ L T span c) := by
  have causal : ∀ i t d, d ∈ R.route i t → t < d.due := by
    intro i t d hd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hd
    have hp' := (Finset.mem_filter.1 (Finset.mem_toList.1 hp)).2
    have : N.src p = .cell i := by
      unfold srcCell at hp'; split at hp' <;> simp_all
    have := delay_pos p i this
    show t < t + R.delay p; linarith
  have forward : ∀ i t d, d ∈ R.route i t → i < d.cell := by
    intro i t d hd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hd
    have hp' := (Finset.mem_filter.1 (Finset.mem_toList.1 hp)).2
    have : N.src p = .cell i := by
      unfold srcCell at hp'; split at hp' <;> simp_all
    exact N.acyclic p i this
  obtain ⟨dates, u, -, fin, ⟨ref, complete⟩, uniq⟩ :=
    acyclic_network_states pos (θ := R.θ) (ε := 3 / 1000) (T := T) (rest := T + span)
      (level := R.level) R.route causal forward (R.startFrom σ L T) (fun _ => rfl) box
      (fun c => (config c).cell) (fun c => (config c).fire)
      (fun c => R.startFrom_rest (rest c)) Spec
      (fun j v => Final j v ∧ RestState (R.θ j) v ∧ v.time = T + span ∧ v.pending = [])
      past (by
        intro dates j below
        obtain ⟨P, v, out, count, hP, reach, rested, date, pend, spec, fin⟩ :=
          cellRun dates j below
        exact ⟨P, v, out, count, hP, reach, rested, date, pend, spec, fin, rested, date, pend⟩)
  have ex : ∃ (w : Snapshot n) (ex : ParameterExecution (familyParameters R.θ) R.route
      (Snapshot.family T (R.startFrom σ L T)) w), ParameterCompleteThrough ex (T + span) :=
    ⟨_, ref, complete⟩
  have hx : ∀ c k, (R.endFrom σ L T span).x c k = (u c).x 0 k := by
    intro c k
    unfold endFrom
    rw [dite_eq_left ex]
    obtain ⟨ex', comp'⟩ := ex.choose_spec
    exact (uniq ex' comp').2 c k
  intro c
  obtain ⟨fc, rc, tc, pc⟩ := fin c
  have rn : RestState (R.θ c) (R.nextFrom σ L T span c) :=
    ⟨rfl, fun _ => rfl, fun _ => rfl,
      by simp only [nextFrom, restOf]; rw [hx]; exact rc.charge,
      fun q => by simp only [nextFrom, restOf]; rw [hx]; exact rc.sensors q,
      by simp only [nextFrom, restOf]; rw [hx]; exact rc.recovery,
      by simp only [nextFrom, restOf]; rw [hx]; exact rc.energy,
      fun q => by simp only [nextFrom, restOf]; rw [hx]; exact rc.caps q⟩
  have e : R.nextFrom σ L T span c = u c :=
    snap_eq_of_rest rn rc (by simp only [nextFrom, restOf]; exact tc.symm)
      (fun k => by simp only [nextFrom, restOf]; exact hx c k) (by simp only [nextFrom, restOf]; exact pc.symm)
  rw [e]
  exact ⟨fc, rc⟩

/-- **The invariant along a history.** If one lesson, allowed at counts `g` (`K g L`), takes
carried cells satisfying `I` at counts `g` to carried cells satisfying `I` at `N.step g L`, then
`I` holds along every history whose every step is allowed, at the synchronous counts. -/
theorem run_inv {T span : ℝ} (I : (Fin n → Snapshot 1) → State Q → Prop)
    (K : State Q → Lesson Line → Prop)
    (step : ∀ σ g L, I σ g → K g L → I (R.nextFrom σ L T span) (N.step g L)) :
    ∀ (h : List (Lesson Line)) (σ : Fin n → Snapshot 1) (g : State Q), I σ g →
      (∀ u L w, h = u ++ L :: w → K (u.foldl N.step g) L) →
      I (R.runFrom T span σ h) (h.foldl N.step g) := by
  intro h
  induction h with
  | nil => intro σ g hI _; exact hI
  | cons L t ih =>
    intro σ g hI hK
    have k0 : K g L := by simpa using hK [] L t rfl
    exact ih _ _ (step σ g L hI k0) (fun u L' w e => by
      have := hK (L :: u) L' w (by rw [e]; rfl)
      simpa using this)

end Realisation

end OrderNecessity.M4
