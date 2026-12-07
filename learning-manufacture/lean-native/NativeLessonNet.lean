import Training.NativeLessonDichotomy

/-! # M2: the native lesson system against the idealised `Net`

`OrderNecessity.Net` uses a linear score `Σ_{p∈S} g_p ≥ θ` on integer counts
from `0` with a uniform cap `C`. The native cell uses the exponential score
`Σ_{p∈S} e^{z_p(k_p)}` with per-port cap counts. This file compares the two on
a single cell whose ports are fed directly by lines (`cellNet θ C`; for
`θ = C = 1` it is `HardHalf.oneCell Port`, the cell of `Universal.netRace`).

* `NetMatch D θ C A` (abstract `ScoreNet` condition): on states bounded by `C`
  and lessons in `A`, the fire predicate of `D` is the linear threshold, and a
  silent native write equals the capped `Net` write.
* `agree`: under `NetMatch`, the two systems have the same runs on every
  history over `A`, the same reachable states, and the same admissible paths
  for every curriculum over `A`.
* Score criteria. `netMatch_one` (`θ = C = 1`, score-threshold firing):
  every lesson of `A` is silent at zero and fires as soon as one of its ports
  carries one dose. `netMatch_zero` (`θ = 0`, any `C`, all lessons): every
  single port fires alone at birth.
* `nativeRace`: a native cell meeting `netMatch_one` on the race lessons
  `{0,2}`, `{1,2}` has the race of `Universal.netRace`, transported step for
  step.
* A precise limit (`one_dose_cap_fires`): in every certified native cell of
  either box, a port that reaches its cap in one dose fires alone from every
  state. So a cap-1 `Net` cell with `θ ≥ 2` that re-pulses a written port
  silently cannot be matched with `K = 1` natively: this needs the M3
  re-gadget. -/

namespace RecursiveLearning.Native.Lesson
open KernelR.Hybrid Set RecursiveLearning.Native RecursiveLearning.Native.Batch
open OrderNecessity

/-! ## 1. Agreement of two systems on an invariant set -/

section Agree

variable {σ α : Type*} {T₁ T₂ : General.System σ α} {A : Set α} {Inv : σ → Prop}

theorem runFrom_agree (pres : ∀ s, Inv s → ∀ a ∈ A, Inv (T₁.step s a))
    (agree : ∀ s, Inv s → ∀ a ∈ A, T₁.step s a = T₂.step s a) :
    ∀ (l : List α) {s : σ}, Inv s → (∀ x ∈ l, x ∈ A) →
      T₁.runFrom s l = T₂.runFrom s l ∧ Inv (T₁.runFrom s l)
  | [], _, hs, _ => ⟨rfl, hs⟩
  | a :: l, s, hs, hl => by
    have ha : a ∈ A := hl a (List.mem_cons_self ..)
    have := runFrom_agree pres agree l (pres s hs a ha) fun x hx => hl x (List.mem_cons_of_mem _ hx)
    simp only [General.System.runFrom_cons]
    rw [← agree s hs a ha]
    exact this

theorem reach_agree (init : T₁.init = T₂.init) (hinit : Inv T₁.init)
    (pres : ∀ s, Inv s → ∀ a ∈ A, Inv (T₁.step s a))
    (agree : ∀ s, Inv s → ∀ a ∈ A, T₁.step s a = T₂.step s a) (s : σ) :
    T₁.Reach A s ↔ T₂.Reach A s := by
  rw [General.System.reach_iff, General.System.reach_iff]
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨l, hl, ?_⟩
    have := (runFrom_agree pres agree l hinit hl).1
    simp only [General.System.run, ← init] at this ⊢
    exact this.symm
  · rintro ⟨l, hl, rfl⟩
    refine ⟨l, hl, ?_⟩
    have := (runFrom_agree pres agree l hinit hl).1
    simp only [General.System.run, ← init] at this ⊢
    exact this

end Agree

/-! ## 2. The single-cell `Net` -/

/-- One guarded cell of `OrderNecessity.Net`, ports fed by lines of the same
name, threshold `θ`, uniform cap `C`. -/
def cellNet (θ C : ℕ) : Net 1 Port Port where
  owner _ := 0
  src p := .line p
  acyclic _ _ h := by cases h
  threshold _ := θ
  cap := C

/-- The cell of `Universal.netRace` is `cellNet 1 1`. -/
theorem oneCell_eq : HardHalf.oneCell Port = cellNet 1 1 := rfl

theorem pulsed_cellNet (θ C : ℕ) (g : State Port) (L : Lesson Port) :
    (cellNet θ C).pulsed g L 0 = L := by
  ext p; rw [Net.mem_pulsed]; simp [cellNet, Net.srcActive]

theorem fires_cellNet (θ C : ℕ) (g : State Port) (L : Lesson Port) :
    (cellNet θ C).fires g L 0 = decide (L.Nonempty ∧ θ ≤ ∑ p ∈ L, g p) := by
  rw [Net.fires_eq, pulsed_cellNet]; rfl

theorem step_cellNet (θ C : ℕ) (g : State Port) (L : Lesson Port) (p : Port) :
    (cellNet θ C).step g L p =
      if p ∈ L ∧ decide (L.Nonempty ∧ θ ≤ ∑ q ∈ L, g q) = false ∧ g p < C then g p + 1
      else g p := by
  have own : (cellNet θ C).owner p = 0 := rfl
  unfold Net.step
  rw [own, pulsed_cellNet, fires_cellNet]
  rfl

/-! ## 3. `ScoreNet` = `Net` on the bounded states -/

/-- The fire predicate of `D` is the linear threshold `θ ≤ Σ k` on states
bounded by `C`, for the non-empty lessons of `A`, and a silent write of `D`
is the capped write of the `Net`. -/
structure NetMatch (D : LessonSys) (θ C : ℕ) (A : Set (Finset Port)) : Prop where
  fire : ∀ k : Counts, (∀ p, k p ≤ C) → ∀ S ∈ A, S.Nonempty →
    (D.fire k S = true ↔ θ ≤ ∑ p ∈ S, k p)
  write : ∀ k : Counts, (∀ p, k p ≤ C) → ∀ S ∈ A, S.Nonempty → D.fire k S = false →
    ∀ p ∈ S, min (k p + 1) (D.K p) = min (k p + 1) C

variable {D : LessonSys} {θ C : ℕ} {A : Set (Finset Port)}

theorem NetMatch.step_eq (m : NetMatch D θ C A) {k : Counts} (hk : ∀ p, k p ≤ C)
    {S : Finset Port} (hS : S ∈ A) : D.step k S = (cellNet θ C).step k S := by
  funext p
  rw [step_cellNet]
  rcases S.eq_empty_or_nonempty with rfl | ne
  · simp [LessonSys.step_not_mem (D := D) (Finset.notMem_empty p)]
  cases hf : D.fire k S
  · have nlt : ¬ θ ≤ ∑ q ∈ S, k q := fun h => by
      have := (m.fire k hk S hS ne).2 h; rw [hf] at this; exact Bool.false_ne_true this
    rw [LessonSys.step_silent hf]
    unfold LessonSys.write
    by_cases hp : p ∈ S
    · have w := m.write k hk S hS ne hf p hp
      simp only [hp, ↓reduceIte, w, ne, nlt, and_false, decide_false, true_and]
      have := hk p
      split_ifs <;> omega
    · simp [hp]
  · have le : θ ≤ ∑ q ∈ S, k q := (m.fire k hk S hS ne).1 hf
    rw [LessonSys.step_fire hf]
    simp [ne, le]

theorem NetMatch.pres (m : NetMatch D θ C A) {k : Counts} (hk : ∀ p, k p ≤ C)
    {S : Finset Port} (hS : S ∈ A) : ∀ p, D.step k S p ≤ C := by
  rw [m.step_eq hk hS]
  exact Net.step_le_cap (N := cellNet θ C) hk S

/-- **`ScoreNet` ≡ `Net`.** Under `NetMatch`, the discrete native system and the
single-cell `Net` have the same run on every history over `A`, the same
reachable states, and the same admissible paths to every state for every
curriculum over `A`. -/
theorem agree (m : NetMatch D θ C A) :
    (∀ h : List (Finset Port), (∀ x ∈ h, x ∈ A) →
      D.sys.run h = (General.NetBridge.sys (cellNet θ C)).run h) ∧
    (∀ s, D.sys.Reach A s ↔ (General.NetBridge.sys (cellNet θ C)).Reach A s) ∧
    (∀ K : Multiset (Finset Port), (∀ x ∈ K, x ∈ A) → ∀ s,
      D.sys.Paths K s = (General.NetBridge.sys (cellNet θ C)).Paths K s) := by
  have pres : ∀ s : Counts, (∀ p, s p ≤ C) → ∀ a ∈ A, ∀ p, D.sys.step s a p ≤ C :=
    fun s hs a ha => m.pres hs ha
  have ag : ∀ s : Counts, (∀ p, s p ≤ C) → ∀ a ∈ A,
      D.sys.step s a = (General.NetBridge.sys (cellNet θ C)).step s a :=
    fun s hs a ha => m.step_eq hs ha
  have run : ∀ h : List (Finset Port), (∀ x ∈ h, x ∈ A) →
      D.sys.run h = (General.NetBridge.sys (cellNet θ C)).run h :=
    fun h hh => (runFrom_agree (Inv := fun s => ∀ p, s p ≤ C) pres ag h
      (fun _ => Nat.zero_le _) hh).1
  refine ⟨run, reach_agree (Inv := fun s => ∀ p, s p ≤ C) rfl (fun _ => Nat.zero_le _) pres ag,
    fun K hK s => ?_⟩
  ext h
  simp only [General.System.Paths, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ah, e⟩
    refine ⟨ah, ?_⟩
    rw [← run h fun x hx => hK x (by rw [← ah]; exact Multiset.mem_coe.2 hx)]
    exact e
  · rintro ⟨ah, e⟩
    refine ⟨ah, ?_⟩
    rw [run h fun x hx => hK x (by rw [← ah]; exact Multiset.mem_coe.2 hx)]
    exact e

/-! ## 4. Score criteria -/

/-- **`θ = C = 1`** (the cell of `netRace`, and the `θ = 1` race and readout
cells of the gadget, at fan-in `≤ 3`). With monotone grid gains, `NetMatch`
holds for score-threshold firing if every lesson of `A` is silent at zero,
fires as soon as any one of its ports carries one dose, and only uses ports
with a cap count `≥ 1`. -/
theorem netMatch_one {c : Grid} (hv : c.Valid) {thr : ℝ}
    (low : ∀ S ∈ A, c.score (fun _ => 0) S < thr)
    (high : ∀ S ∈ A, ∀ p ∈ S,
      thr ≤ Real.exp (c.z p 1) + ∑ q ∈ S.erase p, Real.exp (c.z q 0))
    (room : ∀ S ∈ A, ∀ p ∈ S, 1 ≤ c.K p) :
    NetMatch (c.sys (c.scoreFire thr)) 1 1 A := by
  have zeroOn : ∀ k : Counts, ∀ S : Finset Port, ¬ 1 ≤ ∑ p ∈ S, k p → ∀ p ∈ S, k p = 0 := by
    intro k S h p hp
    have := Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) hp
    omega
  have fireIff : ∀ k : Counts, (∀ p, k p ≤ 1) → ∀ S ∈ A,
      ((c.sys (c.scoreFire thr)).fire k S = true ↔ 1 ≤ ∑ p ∈ S, k p) := by
    intro k hk S hS
    simp only [Grid.sys, Grid.scoreFire, decide_eq_true_eq]
    constructor
    · intro h
      by_contra n
      have e : c.score k S = c.score (fun _ => 0) S :=
        Grid.score_congr fun p hp => zeroOn k S n p hp
      linarith [low S hS]
    · intro h
      obtain ⟨p, hp, kp⟩ : ∃ p ∈ S, k p ≠ 0 := by
        by_contra n
        push Not at n
        have : ∑ p ∈ S, k p = 0 := Finset.sum_eq_zero n
        omega
      have k1 : k p = 1 := by have := hk p; omega
      have split := Finset.add_sum_erase S (fun q => Real.exp (c.z q (k q))) hp
      have rest : ∑ q ∈ S.erase p, Real.exp (c.z q 0) ≤
          ∑ q ∈ S.erase p, Real.exp (c.z q (k q)) :=
        Finset.sum_le_sum fun q _ => Real.exp_le_exp.2 (Grid.z_mono hv q (Nat.zero_le _))
      have := high S hS p hp
      unfold Grid.score
      rw [← split, k1]
      linarith
  refine ⟨fun k hk S hS _ => fireIff k hk S hS, fun k hk S hS _ hf p hp => ?_⟩
  have n : ¬ 1 ≤ ∑ p ∈ S, k p := fun h => by
    have := (fireIff k hk S hS).2 h; rw [hf] at this; exact Bool.false_ne_true this
  rw [zeroOn k S n p hp]
  have := room S hS p hp
  change min (0 + 1) (c.K p) = min (0 + 1) 1
  omega

/-- **`θ = 0`, any cap `C`, every lesson.** If every single port fires alone at
birth, score-threshold firing matches the `θ = 0` cell: both fire on every
non-empty lesson and never write. -/
theorem netMatch_zero {c : Grid} (hv : c.Valid) {thr : ℝ} (C : ℕ)
    (strong : ∀ p, thr ≤ Real.exp (c.z p 0)) :
    NetMatch (c.sys (c.scoreFire thr)) 0 C Set.univ := by
  have fires : ∀ k : Counts, ∀ S : Finset Port, S.Nonempty →
      (c.sys (c.scoreFire thr)).fire k S = true := by
    intro k S ⟨p, hp⟩
    simp only [Grid.sys, Grid.scoreFire, decide_eq_true_eq]
    have one := Finset.single_le_sum (f := fun q => Real.exp (c.z q (k q)))
      (fun _ _ => (Real.exp_pos _).le) hp
    have := Real.exp_le_exp.2 (Grid.z_mono hv p (Nat.zero_le (k p)))
    unfold Grid.score
    linarith [strong p]
  refine ⟨fun k _ S _ ne => ⟨fun _ => Nat.zero_le _, fun _ => fires k S ne⟩,
    fun k _ S _ ne hf => ?_⟩
  rw [fires k S ne] at hf
  exact Bool.noConfusion hf

/-! ## 5. The race of `netRace`, natively -/

/-- The race lessons of `Universal.netRace`. -/
def raceLessons : Set (Finset Port) := {{0, 2}, {1, 2}}

/-- **The native race.** A discrete native cell that matches `cellNet 1 1` on
the race lessons has the race of `Universal.netRace`: the first of `{0,2}`,
`{1,2}` presented is written and blocks the other forever. -/
def nativeRace (m : NetMatch D 1 1 raceLessons) : Universal.Race D.sys where
  s := fun _ => 0
  a := {0, 2}
  b := {1, 2}
  obs := Universal.netRace.obs
  reach := .init
  keepA := by
    intro l hl
    have pres : ∀ s : Counts, (∀ p, s p ≤ 1) → ∀ a ∈ raceLessons, ∀ p, D.sys.step s a p ≤ 1 :=
      fun s hs a ha => m.pres hs ha
    have ag : ∀ s : Counts, (∀ p, s p ≤ 1) → ∀ a ∈ raceLessons,
        D.sys.step s a = (General.NetBridge.sys (cellNet 1 1)).step s a :=
      fun s hs a ha => m.step_eq hs ha
    have ha : ({0, 2} : Finset Port) ∈ raceLessons := by simp [raceLessons]
    have hb : ({1, 2} : Finset Port) ∈ raceLessons := by simp [raceLessons]
    have hl' : ∀ x ∈ l, x ∈ raceLessons := fun x hx => by
      rcases hl x hx with rfl | rfl
      · exact ha
      · exact hb
    have z : ∀ p, (fun _ => 0 : Counts) p ≤ 1 := fun _ => Nat.zero_le _
    rw [(runFrom_agree (Inv := fun s => ∀ p, s p ≤ 1) pres ag l (pres _ z _ ha) hl').1,
      ag _ z _ ha]
    exact Universal.netRace.keepA l hl
  keepB := by
    intro l hl
    have pres : ∀ s : Counts, (∀ p, s p ≤ 1) → ∀ a ∈ raceLessons, ∀ p, D.sys.step s a p ≤ 1 :=
      fun s hs a ha => m.pres hs ha
    have ag : ∀ s : Counts, (∀ p, s p ≤ 1) → ∀ a ∈ raceLessons,
        D.sys.step s a = (General.NetBridge.sys (cellNet 1 1)).step s a :=
      fun s hs a ha => m.step_eq hs ha
    have ha : ({0, 2} : Finset Port) ∈ raceLessons := by simp [raceLessons]
    have hb : ({1, 2} : Finset Port) ∈ raceLessons := by simp [raceLessons]
    have hl' : ∀ x ∈ l, x ∈ raceLessons := fun x hx => by
      rcases hl x hx with rfl | rfl
      · exact ha
      · exact hb
    have z : ∀ p, (fun _ => 0 : Counts) p ≤ 1 := fun _ => Nat.zero_le _
    rw [(runFrom_agree (Inv := fun s => ∀ p, s p ≤ 1) pres ag l (pres _ z _ hb) hl').1,
      ag _ z _ hb]
    exact Universal.netRace.keepB l hl

/-- The native race is a non-commuting pair at the birth state of the native
system (an order trace), and gives OWF-completeness. -/
theorem nativeRace_consequences (m : NetMatch D 1 1 raceLessons) :
    D.sys.step (D.sys.step (fun _ => 0) {0, 2}) {1, 2} ≠
        D.sys.step (D.sys.step (fun _ => 0) {1, 2}) {0, 2} ∧
      Universal.OWFComplete D.sys :=
  ⟨(nativeRace m).noncommuting, Universal.owfComplete_of_race (nativeRace m)⟩

/-- The score conditions of `netMatch_one` on the race lessons, for a
native grid: `{0,2}` and `{1,2}` silent at zero; each fires when any one of its
two ports carries one dose. -/
theorem nativeRace_netMatch {c : Grid} (hv : c.Valid) {thr : ℝ}
    (low02 : Real.exp (c.z 0 0) + Real.exp (c.z 2 0) < thr)
    (low12 : Real.exp (c.z 1 0) + Real.exp (c.z 2 0) < thr)
    (h0 : thr ≤ Real.exp (c.z 0 1) + Real.exp (c.z 2 0))
    (h1 : thr ≤ Real.exp (c.z 1 1) + Real.exp (c.z 2 0))
    (h2a : thr ≤ Real.exp (c.z 2 1) + Real.exp (c.z 0 0))
    (h2b : thr ≤ Real.exp (c.z 2 1) + Real.exp (c.z 1 0))
    (room : ∀ p, 1 ≤ c.K p) :
    NetMatch (c.sys (c.scoreFire thr)) 1 1 raceLessons := by
  refine netMatch_one hv ?_ ?_ fun _ _ p _ => room p
  · intro S hS
    rcases hS with rfl | rfl <;> simp [Grid.score] <;> assumption
  · intro S hS p hp
    rcases hS with rfl | rfl <;> fin_cases hp <;> simp <;> assumption

/-! ## 6. A limit: one-dose caps always fire -/

/-- In a certified native cell of either box, a port that reaches its cap in
one dose (`log cap ≤ z0 + dose`) makes every lesson containing it fire, from
every bounded state: its birth gain is `≥ cap·e^{−dose} ≥ (18/5)·(49/100)`,
above every admissible threshold `(21/20 − 1/10)/(11/20)`. -/
theorem one_dose_cap_fires {θ ε level} {z0 : Port → ℝ} {K : Port → ℕ}
    {fire : Counts → Finset Port → Bool}
    (box : @PhysicalBox 1 θ ε) (config : BatchConfig θ level)
    (capCount : ∀ p, Real.log ((θ 0).cap p) ≤ z0 p + K p * dose θ p)
    (cert : Certified (gridOf θ z0 K) level fire) {p : Port}
    (oneDose : Real.log ((θ 0).cap p) ≤ z0 p + dose θ p)
    {k : Counts} (hk : ∀ q, k q ≤ K q) {S : Finset Port} (hp : p ∈ S) :
    fire k S = true := by
  have hv := gridOf_valid config capCount
  set c := gridOf θ z0 K
  set lc := Real.log ((θ 0).cap p)
  set d := dose θ p
  have d0 : 0 ≤ d := (dose_pos config p).le
  have d1 : d ≤ 3 / 5 := by
    have := (config.entry p).2
    have := (config.exit p).1
    change 8 * ((θ 0).thresholds.error p - (θ 0).thresholds.auxReady p) ≤ 3 / 5
    linarith
  have capLow : 18 / 5 ≤ (θ 0).cap p := by
    have c4 := (box.2 0 p).1.1
    have eb := box.epsilon_bounds.2
    change 4 * (1 - ε) ≤ (θ 0).cap p at c4
    linarith
  have e3 : Real.exp (3 / 10) < 10 / 7 := by
    have := Real.exp_bound_div_one_sub_of_interval' (x := 3 / 10) (by norm_num) (by norm_num)
    norm_num at this ⊢; linarith
  have e6 : Real.exp d < 100 / 49 := by
    have : Real.exp d ≤ Real.exp (3 / 10) * Real.exp (3 / 10) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have p3 := Real.exp_pos (3 / 10)
    nlinarith
  have prod : Real.exp (lc - d) * Real.exp d = (θ 0).cap p := by
    rw [← Real.exp_add, sub_add_cancel, Real.exp_log (box.cap_positive 0 p)]
  have birth : 1764 / 1000 ≤ Real.exp (lc - d) := by
    have := Real.exp_pos (lc - d)
    nlinarith
  have zlow : lc - d ≤ c.z p 0 := by
    change lc - d ≤ min (z0 p + ((0 : ℕ) : ℝ) * d) lc
    simp only [CharP.cast_eq_zero, zero_mul, add_zero]
    exact le_min (by linarith) (by linarith)
  have g : 1764 / 1000 ≤ c.score k S := by
    have one := Finset.single_le_sum (f := fun q => Real.exp (c.z q (k q)))
      (fun _ _ => (Real.exp_pos _).le) hp
    have m := Real.exp_le_exp.2 (Grid.z_mono hv p (Nat.zero_le (k p)))
    have := Real.exp_le_exp.2 zlow
    change Real.exp (c.z p (k p)) ≤ c.score k S at one
    linarith
  by_contra h
  have hf : fire k S = false := by simpa using h
  have := (cert k hk S).2 hf
  have R := response_one_lower
  have := config.fire.2
  nlinarith

end RecursiveLearning.Native.Lesson
