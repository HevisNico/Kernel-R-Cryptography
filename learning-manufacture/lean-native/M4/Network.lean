import M4.Cell
import NativeGadgetM2

/-! # M4: the native execution of one lesson of a `Net`

A `Realisation` of a network `N : Net n Q Line` gives, for every cell, a native device (parameters
`θ c`, FIRE level `level c`, birth log-gains `z0 c`, cap counts `K c` on the three native ports)
and, for every port `p`, its native slot `slot p : Fin 3` and a delay `delay p`:

* a port fed by a line receives the lesson's pulse at `T + delay p` (the lesson's source
  schedule);
* a port fed by a cell `u` receives a pulse `delay p > 0` after every FIRE of `u` (the wire).

**One lesson** (`lessonStart`, `route`): every cell starts at the lesson date `T` in the canonical
rest state with the log-gains of the counts `g` (`restSnap`), its queue holding the line pulses of
the lesson; FIREs are routed along the wires (`route`). This is a `ParameterExecution` of kernel-R's
parameterized semantics for the family of cells (`familyParameters`), i.e. the native semantics of
the whole network. `endState` is the end, at `T + span`, of a complete execution (if any) and
`Phys` reads the counts back from its log-gains (`0` at the birth level, `1` above).

`phys_eq_of_cells` is the composition theorem: if every cell, fed by cells that follow a
description `Spec` of their FIRE dates, has a run to rest following its own description and ending
at the counts `target`, then `Phys g L = target`. It is `acyclic_network_states` (forward wires,
uniqueness of complete runs) applied to the lesson. -/

namespace OrderNecessity.M4

open Finset KernelR.Hybrid RecursiveLearning.Native RecursiveLearning.Native.Lesson
  RecursiveLearning.Native.M4 RecursiveLearning.Native.Batch

set_option linter.unusedSectionVars false

variable {n : ℕ} {Q Line : Type} [Fintype Q] [DecidableEq Q] [DecidableEq Line]

/-- The source cell of a port, if any. -/
def srcCell : Source n Line → Option (Fin n)
  | .line _ => none
  | .cell u => some u

/-- A port fed by a line of the lesson. -/
def lineIn (L : Lesson Line) : Source n Line → Bool
  | .line l => decide (l ∈ L)
  | .cell _ => false

/-- Native realisation data. -/
structure Realisation (N : Net n Q Line) where
  slot : Q → KernelR.Hybrid.Port
  delay : Q → ℝ
  θ : Fin n → Fin 1 → Parameters
  level : Fin n → ℝ
  z0 : Fin n → KernelR.Hybrid.Port → ℝ
  K : Fin n → KernelR.Hybrid.Port → ℕ

variable {N : Net n Q Line}

/-- The canonical rest state of a cell: rest charges, recovery `2/25`, full reserve. -/
noncomputable def restSnap (T : ℝ) (z : KernelR.Hybrid.Port → ℝ) (P : List (Delivery 1)) :
    Snapshot 1 where
  time := T
  x := fun _ c => match c with
    | .q => 1 / 10
    | .m _ => 1 / 40
    | .z p => z p
    | .b => 2 / 25
    | .energy => 100
  main := fun _ => .ready
  aux := fun _ _ => .ready
  raw := fun _ _ => none
  pending := P

/-- Counts read back from a log-gain: `0` at the birth level, `1` above it. -/
noncomputable def readK (zv z0 : ℝ) : ℕ := by
  classical exact if zv = z0 then 0 else 1

/-- A port fed by a cell that fires (has a FIRE date). -/
def cellActive (N : Net n Q Line) (dates : Fin n → List ℝ) (p : Q) : Bool :=
  match srcCell (N.src p) with
  | some i => !(dates i).isEmpty
  | none => false

namespace Realisation

variable (R : Realisation N)

/-- The wires: a FIRE of `i` at `t` reaches every port fed by `i`, `delay p` later. -/
noncomputable def route : Router n := fun i t =>
  (univ.filter fun p => srcCell (N.src p) = some i).toList.map
    fun p => ⟨N.owner p, R.slot p, t + R.delay p⟩

open Classical in
/-- The counts of cell `c` in its native slots (`0` on unused slots). -/
noncomputable def kOf (g : State Q) (c : Fin n) (q : KernelR.Hybrid.Port) : ℕ :=
  if h : ∃ p, N.owner p = c ∧ R.slot p = q then g h.choose else 0

/-- The lesson's line pulses for cell `c`. -/
noncomputable def lineQueue (L : Lesson Line) (T : ℝ) (c : Fin n) : List (Delivery 1) :=
  (univ.filter fun p => N.owner p = c ∧ lineIn L (N.src p) = true).toList.map
    fun p => ⟨0, R.slot p, T + R.delay p⟩

/-- The start of one lesson: every cell at rest at `T`, at the log-gains of `g`. -/
noncomputable def lessonStart (g : State Q) (L : Lesson Line) (T : ℝ) (c : Fin n) : Snapshot 1 :=
  restSnap T (fun q => (gridOf (R.θ c) (R.z0 c) (R.K c)).z q (R.kOf g c q)) (R.lineQueue L T c)

open Classical in
/-- The end of a complete execution of the lesson through `T + span` (if one exists). -/
noncomputable def endState (g : State Q) (L : Lesson Line) (T span : ℝ) : Snapshot n :=
  if h : ∃ (w : Snapshot n) (ex : ParameterExecution (familyParameters R.θ) R.route
      (Snapshot.family T (R.lessonStart g L T)) w), ParameterCompleteThrough ex (T + span)
  then h.choose else Snapshot.family T (R.lessonStart g L T)

/-- **The physical outcome of one lesson**, read in counts. -/
noncomputable def Phys (T span : ℝ) (g : State Q) (L : Lesson Line) : State Q := fun p =>
  readK ((R.endState g L T span).x (N.owner p) (.z (R.slot p))) (R.z0 (N.owner p) (R.slot p))

theorem restSnap_rest {θ : Fin 1 → Parameters} {T : ℝ} {z : KernelR.Hybrid.Port → ℝ}
    {P : List (Delivery 1)} (caps : ∀ q, z q ≤ Real.log ((θ 0).cap q)) :
    RestState θ (restSnap T z P) where
  main := rfl
  aux := fun _ => rfl
  raw := fun _ => rfl
  charge := by simp [restSnap]
  sensors := fun _ => by simp only [restSnap, RestBand]; norm_num
  recovery := by simp only [restSnap]; norm_num
  energy := by simp only [restSnap]; norm_num
  caps := caps

/-- **Composition of one lesson.** -/
theorem phys_eq_of_cells (pos : 0 < n) {T span : ℝ} {g : State Q} {L : Lesson Line}
    {target : State Q}
    (delay_pos : ∀ p u, N.src p = .cell u → 0 < R.delay p)
    (box : ∀ c, @PhysicalBox 1 (R.θ c) (3 / 1000)) (config : ∀ c, BatchConfig (R.θ c) (R.level c))
    (caps : ∀ c q, (gridOf (R.θ c) (R.z0 c) (R.K c)).z q (R.kOf g c q) ≤
      Real.log ((R.θ c 0).cap q))
    (Spec : Fin n → (Fin n → List ℝ) → Prop)
    (past : ∀ (j : Fin n) (dates dates' : Fin n → List ℝ),
      (∀ i, i ≤ j → dates i = dates' i) → Spec j dates → Spec j dates')
    (cellRun : ∀ (dates : Fin n → List ℝ) (j : Fin n), (∀ i, i < j → Spec i dates) →
      ∃ (P : List (Delivery 1)) (u : Snapshot 1) (out : List ℝ) (count : ℕ),
        (P : Multiset (Delivery 1)) =
          ((R.lessonStart g L T j).pending : Multiset (Delivery 1)) +
            incoming R.route dates j ∧
        Reach (R.θ j) (requeued (R.lessonStart g L T j) P) u out count ∧
        RestState (R.θ j) u ∧ u.time = T + span ∧ u.pending = [] ∧
        Spec j (Function.update dates j out) ∧
        ∀ p, N.owner p = j → readK (u.x 0 (.z (R.slot p))) (R.z0 j (R.slot p)) = target p) :
    R.Phys T span g L = target := by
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
      (level := R.level) R.route causal forward (R.lessonStart g L T) (fun _ => rfl) box
      (fun c => (config c).cell) (fun c => (config c).fire)
      (fun c => restSnap_rest (caps c)) Spec
      (fun j u => ∀ p, N.owner p = j → readK (u.x 0 (.z (R.slot p))) (R.z0 j (R.slot p)) = target p)
      past cellRun
  have ex : ∃ (w : Snapshot n) (ex : ParameterExecution (familyParameters R.θ) R.route
      (Snapshot.family T (R.lessonStart g L T)) w), ParameterCompleteThrough ex (T + span) :=
    ⟨_, ref, complete⟩
  funext p
  unfold Phys endState
  rw [dite_eq_left ex]
  obtain ⟨ex', comp'⟩ := ex.choose_spec
  rw [(uniq ex' comp').2 (N.owner p) (.z (R.slot p))]
  exact fin (N.owner p) p rfl

/-! ## The queue of a cell: line pulses and routed FIREs -/


/-- The arrival date of the pulse of port `p`. -/
def arrDate (T : ℝ) (dates : Fin n → List ℝ) (p : Q) : ℝ :=
  match srcCell (N.src p) with
  | some i => (dates i).headD 0 + R.delay p
  | none => T + R.delay p

theorem coe_toList_map {X : Type} (A : Finset Q) (f : Q → X) :
    ((A.toList.map f : List X) : Multiset X) = ∑ p ∈ A, ({f p} : Multiset X) := by
  rw [← Multiset.map_coe, Finset.coe_toList, Finset.sum_eq_multiset_sum]
  exact (Multiset.sum_map_singleton _).symm.trans (by rw [Multiset.map_map]; rfl)

theorem coe_filterMap_ite {X : Type} (φ : Q → Prop) [DecidablePred φ] (f : Q → X) :
    ∀ l : List Q, ((l.filterMap fun p => if φ p then some (f p) else none : List X) : Multiset X) =
      (((l.filter fun p => decide (φ p)).map f : List X) : Multiset X)
  | [] => rfl
  | p :: l => by
    by_cases h : φ p
    · simp only [List.filterMap_cons, h, ↓reduceIte, List.filter_cons, decide_true,
        List.map_cons]
      rw [← Multiset.cons_coe, ← Multiset.cons_coe, coe_filterMap_ite φ f l]
    · simp only [List.filterMap_cons, h, ↓reduceIte, List.filter_cons, decide_false]
      exact coe_filterMap_ite φ f l

theorem coe_filter_toList_map {X : Type} (A : Finset Q) (φ : Q → Prop) [DecidablePred φ]
    (f : Q → X) :
    ((((A.toList.filter fun p => decide (φ p)).map f) : List X) : Multiset X) =
      ∑ p ∈ A.filter φ, ({f p} : Multiset X) := by
  rw [← Multiset.map_coe, ← Multiset.filter_coe, Finset.coe_toList, ← Finset.filter_val,
    Finset.sum_eq_multiset_sum]
  exact (Multiset.sum_map_singleton _).symm.trans (by rw [Multiset.map_map]; rfl)

/-- **The routed pulses received by cell `j`.** -/
theorem incoming_eq (dates : Fin n → List ℝ) (j : Fin n)
    (hd : ∀ i, i < j → dates i = [] ∨ ∃ t, dates i = [t]) :
    incoming R.route dates j =
      ∑ p ∈ univ.filter (fun p => N.owner p = j ∧ cellActive N dates p = true),
        ({⟨0, R.slot p, R.arrDate 0 dates p⟩} : Multiset (Delivery 1)) := by
  classical
  let F : Q → Multiset (Delivery 1) := fun p => {⟨0, R.slot p, R.arrDate 0 dates p⟩}
  let idx : Q → Fin n := fun p => (srcCell (N.src p)).getD j
  have term : ∀ i, ((((dates i).flatMap (R.route i)).filterMap (Delivery.toCell j) :
      List (Delivery 1)) : Multiset (Delivery 1)) =
      ∑ p ∈ (univ.filter (fun p => N.owner p = j ∧ cellActive N dates p = true)).filter
        (fun p => idx p = i), F p := by
    intro i
    by_cases hij : i < j
    · rcases hd i hij with h | ⟨t, h⟩
      · rw [h]
        symm; apply Finset.sum_eq_zero
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        obtain ⟨⟨-, ha⟩, hi⟩ := hp
        exfalso
        unfold cellActive at ha
        simp only [idx] at hi
        split at ha
        · rename_i u hu; rw [hu] at hi; simp at hi; subst hi; rw [h] at ha; simp at ha
        · simp at ha
      · rw [h, List.flatMap_singleton]
        unfold route
        rw [List.filterMap_map]
        have e : (Delivery.toCell j ∘ fun p => (⟨N.owner p, R.slot p, t + R.delay p⟩ :
            Delivery n)) = fun p => if N.owner p = j then
              some (⟨0, R.slot p, t + R.delay p⟩ : Delivery 1) else none := by
          funext p; simp [Delivery.toCell]
        rw [e, coe_filterMap_ite, coe_filter_toList_map, Finset.filter_filter]
        have hset : (univ.filter fun p => srcCell (N.src p) = some i ∧ N.owner p = j) =
            (univ.filter (fun p => N.owner p = j ∧ cellActive N dates p = true)).filter
              (fun p => idx p = i) := by
          ext p
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and, idx, cellActive]
          constructor
          · rintro ⟨hs, ho⟩
            rw [hs]; simp [h, ho]
          · rintro ⟨⟨ho, ha⟩, hi⟩
            refine ⟨?_, ho⟩
            revert ha hi
            cases hsc : srcCell (N.src p) with
            | none => simp
            | some u => intro h1 h2; simp_all
        rw [hset]
        apply Finset.sum_congr rfl
        intro p hp
        rw [← hset] at hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [F, arrDate, hp.1, h, List.headD_cons]
    · have e : ((dates i).flatMap (R.route i)).filterMap (Delivery.toCell j) = [] := by
        apply List.filterMap_eq_nil_iff.mpr
        intro d hd
        obtain ⟨t, -, ht⟩ := List.mem_flatMap.mp hd
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
        have hp' := (Finset.mem_filter.1 (Finset.mem_toList.1 hp)).2
        have hs : N.src p = .cell i := by
          unfold srcCell at hp'; split at hp' <;> simp_all
        have lt := N.acyclic p i hs
        have : N.owner p ≠ j := fun e => hij (e ▸ lt)
        simp [Delivery.toCell, this]
      rw [e]
      symm; apply Finset.sum_eq_zero
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨⟨ho, ha⟩, hi⟩ := hp
      exfalso
      unfold cellActive at ha
      simp only [idx] at hi
      split at ha
      · rename_i u hu
        rw [hu] at hi; simp at hi; subst hi
        have := N.acyclic p u (by unfold srcCell at hu; split at hu <;> simp_all)
        exact hij (ho ▸ this)
      · simp at ha
  unfold incoming
  simp only [term]
  exact Finset.sum_fiberwise_of_maps_to (fun p _ => Finset.mem_univ (idx p)) F

/-- The pulsed ports of cell `j`: fed by a line of the lesson or by a cell with a FIRE date. -/
noncomputable def activePorts (N : Net n Q Line) (L : Lesson Line) (dates : Fin n → List ℝ) (j : Fin n) : Finset Q :=
  univ.filter fun p => N.owner p = j ∧ (lineIn L (N.src p) = true ∨ cellActive N dates p = true)

/-- **The queue of cell `j`** in native slots: one delivery per pulsed port, at its arrival
date. -/
theorem queue_eq (L : Lesson Line) (T : ℝ) (dates : Fin n → List ℝ) (j : Fin n)
    (hd : ∀ i, i < j → dates i = [] ∨ ∃ t, dates i = [t])
    (inj : ∀ p q, N.owner p = j → N.owner q = j → R.slot p = R.slot q → p = q)
    (a : KernelR.Hybrid.Port → ℝ) (ha : ∀ p ∈ activePorts N L dates j, a (R.slot p) = R.arrDate T dates p) :
    ((arrivalQueue ((activePorts N L dates j).image R.slot) a : List (Delivery 1)) :
        Multiset (Delivery 1)) =
      ((R.lineQueue L T j : List (Delivery 1)) : Multiset (Delivery 1)) +
        incoming R.route dates j := by
  classical
  rw [R.incoming_eq dates j hd]
  unfold arrivalQueue lineQueue
  rw [coe_toList_map, coe_toList_map,
    Finset.sum_image (fun p hp q hq e => inj p q (Finset.mem_filter.1 hp).2.1
      (Finset.mem_filter.1 hq).2.1 e)]
  have split : activePorts N L dates j =
      (univ.filter fun p => N.owner p = j ∧ lineIn L (N.src p) = true) ∪
        (univ.filter fun p => N.owner p = j ∧ cellActive N dates p = true) := by
    ext p; simp only [activePorts, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    tauto
  have disj : Disjoint (univ.filter fun p => N.owner p = j ∧ lineIn L (N.src p) = true)
      (univ.filter fun p => N.owner p = j ∧ cellActive N dates p = true) := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    unfold lineIn at h1; unfold cellActive at h2
    cases hs : N.src p <;> simp_all [srcCell]
  rw [split, Finset.sum_union disj]
  congr 1
  · apply Finset.sum_congr rfl
    intro p hp
    have hp' : p ∈ activePorts N L dates j := by rw [split]; exact Finset.mem_union_left _ hp
    rw [ha p hp']
    have h1 := (Finset.mem_filter.1 hp).2.2
    unfold lineIn at h1
    unfold arrDate
    cases hs : N.src p <;> simp_all [srcCell]
  · apply Finset.sum_congr rfl
    intro p hp
    have hp' : p ∈ activePorts N L dates j := by rw [split]; exact Finset.mem_union_right _ hp
    rw [ha p hp']
    have h1 := (Finset.mem_filter.1 hp).2.2
    unfold cellActive at h1
    unfold arrDate
    cases hs : N.src p <;> simp_all [srcCell]

end Realisation

end OrderNecessity.M4
