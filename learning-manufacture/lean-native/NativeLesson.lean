import Training.NativeBatchClip
import Training.StopLearningLatency
import Training.TrainingLoop
import General

/-! # M2: the native lesson system (firing predicate on the dose grid)

Bridge M2 of the physical dichotomy. M1 (`Batch.Clip.native_batch_step`,
`Batch.Clip.native_batch_step_unique`) says that a rested cell, pulsed on a
port set `S`, either FIREs (all `z`, `b` unchanged) or is silent with
`z_q ↦ min (z_q + dose_q) (log cap_q)` on `S`. The branch is the native
predicate `BatchFires`, which depends on the exact rest charge.

This file turns M1 into a *discrete* system.

* `LessonSys`: state = per-port dose counts `k : Port → ℕ`, lesson = port
  set `S`, per-port cap counts `K`, and an abstract fire predicate. Step:
  if `fire k S` nothing changes, else every `p ∈ S` gets one dose, clipped
  at `K p`.
* `Grid`: realised per-port parameters `z0`, `d`, `lc` (= log cap) and cap
  counts `K`. Count `j` of port `p` stands for the log-gain
  `Grid.z p j = min (z0 p + j·d p) (lc p)`; the score of `S` at `k` is
  `Σ_{p∈S} e^{z p (k p)}`. The only cap hypothesis is `lc ≤ z0 + K·d`
  (`K` is a *certified capped count*: the gain is at the cap after `K`
  doses). Grid levels may sit arbitrarily close under the cap (port 1 at
  `k = 2`, 0.4 % under the cap 4): counts need not be injective.
* The fire decision. At rest (`q ∈ [1/10, 1/10 + 1/10000]`) the pulse
  response is monotone on the pulse (`response_strictMono_pulse`), so
  `level ≤ 1/10 + G·response 1` ⇒ `BatchFires`, and
  `1/10 + 1/10000 + G·response 1 < level` ⇒ `¬ BatchFires`
  (`batchFires_of_le`, `not_batchFires_of_lt`). `Certified` asks that the
  discrete fire predicate lands on the correct side of this window at every
  grid point. For the score-threshold predicate it follows from a relative
  margin of 1/8000 (`certified_of_relMargin`), far below the simulated
  μ = 2.79 %.
* `native_lesson_step` (+ `_unique`) and `native_lesson_run`: a spaced native
  lesson sequence realises the discrete system step for step: same counts
  (via `Corr`), same number of FIREs, `b` unchanged, back at rest. -/

namespace RecursiveLearning.Native.Lesson
open KernelR.Hybrid Set RecursiveLearning.Native RecursiveLearning.Native.Batch

/-! ## 1. The discrete lesson system -/

/-- Per-port dose counts. -/
abbrev Counts := Port → ℕ

/-- A discrete single cell: cap counts and a fire predicate. -/
structure LessonSys where
  K : Port → ℕ
  fire : Counts → Finset Port → Bool

namespace LessonSys

variable (D : LessonSys)

/-- One dose on every port of `S`, clipped at the cap count. -/
def write (k : Counts) (S : Finset Port) : Counts :=
  fun p => if p ∈ S then min (k p + 1) (D.K p) else k p

/-- One lesson: fire and write nothing, or write one dose on `S`. -/
def step (k : Counts) (S : Finset Port) : Counts :=
  if D.fire k S then k else D.write k S

/-- The lesson system as a deterministic `General.System`, born at zero. -/
def sys : General.System Counts (Finset Port) := ⟨D.step, fun _ => 0⟩

/-- Number of firing lessons along a history. -/
def firesAlong : Counts → List (Finset Port) → ℕ
  | _, [] => 0
  | k, S :: l => (if D.fire k S then 1 else 0) + firesAlong (D.step k S) l

/-- Counts within the cap counts. -/
def Bounded (k : Counts) : Prop := ∀ p, k p ≤ D.K p

variable {D}

theorem step_fire {k : Counts} {S : Finset Port} (h : D.fire k S = true) : D.step k S = k := by
  simp [step, h]

theorem step_silent {k : Counts} {S : Finset Port} (h : D.fire k S = false) :
    D.step k S = D.write k S := by
  simp [step, h]

theorem step_not_mem {k : Counts} {S : Finset Port} {p : Port} (hp : p ∉ S) :
    D.step k S p = k p := by
  unfold step write; split_ifs <;> simp [hp]

theorem bounded_step {k : Counts} (hk : D.Bounded k) (S : Finset Port) :
    D.Bounded (D.step k S) := by
  intro p
  unfold step
  split_ifs
  · exact hk p
  · unfold write
    split_ifs
    · exact Nat.min_le_right _ _
    · exact hk p

theorem bounded_zero : D.Bounded (fun _ => 0) := fun _ => Nat.zero_le _

theorem bounded_runFrom : ∀ (l : List (Finset Port)) {k : Counts}, D.Bounded k →
    D.Bounded (D.sys.runFrom k l)
  | [], _, hk => hk
  | S :: l, _, hk => bounded_runFrom l (bounded_step hk S)

end LessonSys

/-! ## 2. The dose grid and its score -/

/-- Realised per-port parameters of one native cell: initial log-gain `z0`,
whole dose `d`, log cap `lc`, certified cap count `K`. -/
structure Grid where
  z0 : Port → ℝ
  d : Port → ℝ
  lc : Port → ℝ
  K : Port → ℕ

namespace Grid

variable (c : Grid)

/-- The log-gain of port `p` after `j` doses. -/
noncomputable def z (p : Port) (j : ℕ) : ℝ := min (c.z0 p + j * c.d p) (c.lc p)

/-- The summed gain `Σ_{p∈S} e^{z_p}` at counts `k`: the native firing score. -/
noncomputable def score (k : Counts) (S : Finset Port) : ℝ := ∑ p ∈ S, Real.exp (c.z p (k p))

/-- Doses are non-negative and `K` doses reach the cap. -/
structure Valid : Prop where
  dose_nonneg : ∀ p, 0 ≤ c.d p
  capCount : ∀ p, c.lc p ≤ c.z0 p + c.K p * c.d p

/-- The discrete system of a grid with a fire predicate. -/
def sys (fire : Counts → Finset Port → Bool) : LessonSys := ⟨c.K, fire⟩

/-- Score-threshold firing: `thr ≤ score`. -/
noncomputable def scoreFire (thr : ℝ) (k : Counts) (S : Finset Port) : Bool :=
  decide (thr ≤ c.score k S)

variable {c}

theorem z_mono (hv : c.Valid) (p : Port) {i j : ℕ} (h : i ≤ j) : c.z p i ≤ c.z p j := by
  unfold z
  have : (i : ℝ) * c.d p ≤ j * c.d p :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) (hv.dose_nonneg p)
  exact min_le_min (by linarith) le_rfl

theorem score_nonneg (k : Counts) (S : Finset Port) : 0 ≤ c.score k S :=
  Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

/-- Monotone scores: more doses never lower the score. -/
theorem score_mono (hv : c.Valid) {k k' : Counts} (h : ∀ p, k p ≤ k' p) (S : Finset Port) :
    c.score k S ≤ c.score k' S :=
  Finset.sum_le_sum fun p _ => Real.exp_le_exp.2 (z_mono hv p (h p))

theorem score_subset {S S' : Finset Port} (sub : S ⊆ S') (k : Counts) :
    c.score k S ≤ c.score k S' :=
  Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => (Real.exp_pos _).le

/-- The score of `S` reads only the counts on `S`. -/
theorem score_congr {k k' : Counts} {S : Finset Port} (h : ∀ p ∈ S, k p = k' p) :
    c.score k S = c.score k' S :=
  Finset.sum_congr rfl fun p hp => by rw [h p hp]

/-- **The clipped write on the grid.** The native silent write
`min (z + d) lc` at count `j ≤ K` is the grid level of `min (j+1) K`. -/
theorem z_write (hv : c.Valid) (p : Port) {j : ℕ} (hj : j ≤ c.K p) :
    min (c.z p j + c.d p) (c.lc p) = c.z p (min (j + 1) (c.K p)) := by
  have d0 := hv.dose_nonneg p
  have cap := hv.capCount p
  rcases Nat.lt_or_ge j (c.K p) with hlt | hge
  · rw [Nat.min_eq_left (by omega)]
    unfold z
    push_cast
    rcases le_total (c.z0 p + j * c.d p) (c.lc p) with h | h
    · rw [min_eq_left h]; ring_nf
    · rw [min_eq_right h, min_eq_right (by linarith), min_eq_right (by nlinarith)]
  · have e : j = c.K p := le_antisymm hj hge
    rw [Nat.min_eq_right (by omega), ← e]
    unfold z
    rw [e, min_eq_right cap, min_eq_right (by linarith)]

end Grid

/-! ## 3. The native fire decision on the grid -/

/-- At rest, reaching the level at the end of the pulse fires. -/
theorem batchFires_of_le {θ : Fin 1 → Parameters} {s : Snapshot 1} {S : Finset Port}
    {level : ℝ} (state : RestState θ s)
    (h : level ≤ 1 / 10 + batchDrive s S * response 1) : BatchFires s S level := by
  refine ⟨s.time + 1, ⟨by linarith, le_rfl⟩, ?_⟩
  have e : s.time + 1 - s.time = 1 := by ring
  unfold readyPulse
  rw [e]
  have := state.charge.1
  have : 0 ≤ (s.x 0 .q - 1 / 10) * Real.exp (-(1 / 2) * 1) :=
    mul_nonneg (by linarith) (Real.exp_pos _).le
  linarith

/-- At rest, staying `1/10000` under the level at the end of the pulse is
silent: the response rises throughout the pulse and the rest charge decays. -/
theorem not_batchFires_of_lt {θ : Fin 1 → Parameters} {s : Snapshot 1} {S : Finset Port}
    {level : ℝ} (state : RestState θ s)
    (h : 1 / 10 + 1 / 10000 + batchDrive s S * response 1 < level) :
    ¬ BatchFires s S level := by
  rintro ⟨t, ht, hl⟩
  have u0 : 0 ≤ t - s.time := by linarith [ht.1]
  have u1 : t - s.time ≤ 1 := by linarith [ht.2]
  have r1 : response (t - s.time) ≤ response 1 :=
    response_strictMono_pulse.monotoneOn ⟨u0, u1⟩ ⟨zero_le_one, le_rfl⟩ u1
  have G0 := batchDrive_nonneg s S
  have e1 : Real.exp (-(1 / 2) * (t - s.time)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have c1 := state.charge.1
  have c2 := state.charge.2
  have dec : (s.x 0 .q - 1 / 10) * Real.exp (-(1 / 2) * (t - s.time)) ≤ 1 / 10000 := by
    calc (s.x 0 .q - 1 / 10) * Real.exp (-(1 / 2) * (t - s.time))
        ≤ (s.x 0 .q - 1 / 10) * 1 :=
          mul_le_mul_of_nonneg_left e1 (by linarith)
      _ ≤ 1 / 10000 := by linarith
  have drv : batchDrive s S * response (t - s.time) ≤ batchDrive s S * response 1 :=
    mul_le_mul_of_nonneg_left r1 G0
  unfold readyPulse at hl
  linarith

/-- The discrete fire predicate lands on the correct side of the native
window `[level − 1/10 − 1/10000, level − 1/10]` (for `G·response 1`) at every
bounded grid point. -/
def Certified (c : Grid) (level : ℝ) (fire : Counts → Finset Port → Bool) : Prop :=
  ∀ k : Counts, (∀ p, k p ≤ c.K p) → ∀ S : Finset Port,
    (fire k S = true → level ≤ 1 / 10 + c.score k S * response 1) ∧
    (fire k S = false → 1 / 10 + 1 / 10000 + c.score k S * response 1 < level)

/-- The score threshold of a realised FIRE level. -/
noncomputable def thrOf (level : ℝ) : ℝ := (level - 1 / 10) / response 1

/-- Grid margin: every bounded grid score is above the threshold, or below
it by the native window. -/
def GridMargin (c : Grid) (level : ℝ) : Prop :=
  ∀ k : Counts, (∀ p, k p ≤ c.K p) → ∀ S : Finset Port,
    thrOf level ≤ c.score k S ∨ c.score k S * response 1 + 1 / 10000 < level - 1 / 10

theorem certified_of_margin {c : Grid} {level : ℝ} (m : GridMargin c level) :
    Certified c level (c.scoreFire (thrOf level)) := by
  intro k hk S
  have R := response_one_pos
  have key : thrOf level ≤ c.score k S ↔ level - 1 / 10 ≤ c.score k S * response 1 := by
    unfold thrOf; rw [div_le_iff₀ R]
  constructor
  · intro h
    have := key.1 (by simpa [Grid.scoreFire] using h)
    linarith
  · intro h
    have nlt : ¬ thrOf level ≤ c.score k S := by simpa [Grid.scoreFire] using h
    rcases m k hk S with h' | h'
    · exact absurd h' nlt
    · linarith

/-- A relative margin of `1/8000` around the threshold suffices (for every
admissible FIRE level `≥ 19/20`). The simulated ±0.3 % box margin is
`μ = 2.79 %`. -/
theorem margin_of_relative {c : Grid} {level : ℝ} (hl : 19 / 20 ≤ level)
    (rel : ∀ k : Counts, (∀ p, k p ≤ c.K p) → ∀ S : Finset Port,
      thrOf level ≤ c.score k S ∨ c.score k S ≤ (1 - 1 / 8000) * thrOf level) :
    GridMargin c level := by
  intro k hk S
  rcases rel k hk S with h | h
  · exact Or.inl h
  · right
    have R := response_one_pos
    have e : thrOf level * response 1 = level - 1 / 10 := by
      unfold thrOf; field_simp
    have := mul_le_mul_of_nonneg_right h R.le
    nlinarith

theorem certified_of_relMargin {c : Grid} {level : ℝ} (hl : 19 / 20 ≤ level)
    (rel : ∀ k : Counts, (∀ p, k p ≤ c.K p) → ∀ S : Finset Port,
      thrOf level ≤ c.score k S ∨ c.score k S ≤ (1 - 1 / 8000) * thrOf level) :
    Certified c level (c.scoreFire (thrOf level)) :=
  certified_of_margin (margin_of_relative hl rel)

/-! ## 4. The native cell realises the lesson system -/

/-- The grid of a fabricated cell: dose and log cap are the realised ones. -/
noncomputable def gridOf (θ : Fin 1 → Parameters) (z0 : Port → ℝ) (K : Port → ℕ) : Grid :=
  ⟨z0, dose θ, fun p => Real.log ((θ 0).cap p), K⟩

/-- The native state carries the counts `k`: every log-gain is the grid level. -/
def Corr (c : Grid) (s : Snapshot 1) (k : Counts) : Prop := ∀ p, s.x 0 (.z p) = c.z p (k p)

theorem dose_pos {θ : Fin 1 → Parameters} {level : ℝ} (config : BatchConfig θ level)
    (p : Port) : 0 < dose θ p := by
  have := (config.exit p).2
  unfold dose; linarith

theorem gridOf_valid {θ : Fin 1 → Parameters} {level : ℝ} (config : BatchConfig θ level)
    {z0 : Port → ℝ} {K : Port → ℕ}
    (capCount : ∀ p, Real.log ((θ 0).cap p) ≤ z0 p + K p * dose θ p) :
    (gridOf θ z0 K).Valid :=
  ⟨fun p => (dose_pos config p).le, capCount⟩

theorem batchDrive_of_corr {c : Grid} {s : Snapshot 1} {k : Counts} (h : Corr c s k)
    (S : Finset Port) : batchDrive s S = c.score k S :=
  Finset.sum_congr rfl fun p _ => by rw [h p]

/-- Any rest state is at the grid origin of its own gains: take `z0` to be
the present log-gains (they are below the log caps at rest). -/
theorem corr_origin {θ : Fin 1 → Parameters} {s : Snapshot 1} (state : RestState θ s)
    (K : Port → ℕ) : Corr (gridOf θ (fun p => s.x 0 (.z p)) K) s (fun _ => 0) := by
  intro p
  change s.x 0 (.z p) = min (s.x 0 (.z p) + ((0 : ℕ) : ℝ) * dose θ p) (Real.log ((θ 0).cap p))
  simp only [CharP.cast_eq_zero, zero_mul, add_zero]
  exact (min_eq_left (state.caps p)).symm

/-- **The native lesson step.** A rested cell in the M1 regime, whose gains
sit on the grid at counts `k`, pulsed on `S` from now with the next delivery
`≥ 24` later, executes exactly the discrete step: back at rest at `rest`, with
`b` unchanged, one FIRE iff `fire k S`, and gains at the counts
`step k S`. -/
theorem native_lesson_step {θ ε level rest} {s : Snapshot 1} {S : Finset Port}
    {later : List (Delivery 1)} {z0 : Port → ℝ} {K : Port → ℕ}
    {fire : Counts → Finset Port → Bool} {k : Counts}
    (box : @PhysicalBox 1 θ ε) (config : BatchConfig θ level) (state : RestState θ s)
    (recovery : 7 / 100 ≤ s.x 0 .b ∧ s.x 0 .b ≤ 1 / 10)
    (capCount : ∀ p, Real.log ((θ 0).cap p) ≤ z0 p + K p * dose θ p)
    (cert : Certified (gridOf θ z0 K) level fire)
    (corr : Corr (gridOf θ z0 K) s k) (bdd : ∀ p, k p ≤ K p)
    (queue : s.pending = batchQueue s.time S.toList later) (wait : s.time + 24 ≤ rest)
    (laterDue : ∀ d ∈ later, rest ≤ d.due) :
    ∃ u, Runs θ s u (if fire k S then 1 else 0) ∧ RestState θ u ∧ u.time = rest ∧
      u.pending = later ∧ u.x 0 .b = s.x 0 .b ∧
      Corr (gridOf θ z0 K) u (((gridOf θ z0 K).sys fire).step k S) := by
  have hv := gridOf_valid config capCount
  obtain ⟨u, n, run, rested, date, pend, b, branch⟩ :=
    Batch.Clip.native_batch_step box config state recovery (Finset.nodup_toList S) queue wait
      laterDue
  rw [Finset.toList_toFinset] at branch
  have drive := batchDrive_of_corr corr S
  cases hf : fire k S
  · -- silent
    have nf : ¬ BatchFires s S level :=
      not_batchFires_of_lt state (by rw [drive]; exact (cert k bdd S).2 hf)
    rcases branch with ⟨f, -⟩ | ⟨-, n0, inS, outS⟩
    · exact absurd f nf
    subst n0
    refine ⟨u, run, rested, date, pend, b, fun p => ?_⟩
    rw [LessonSys.step_silent (D := (gridOf θ z0 K).sys fire) hf]
    unfold LessonSys.write
    by_cases hp : p ∈ S
    · rw [inS p hp, corr p]
      simp only [hp, ↓reduceIte]
      exact (gridOf θ z0 K).z_write hv p (bdd p) |>.trans rfl
    · rw [outS p hp, corr p]
      simp only [hp, ↓reduceIte]
  · -- fire
    have f : BatchFires s S level :=
      batchFires_of_le state (by rw [drive]; exact (cert k bdd S).1 hf)
    rcases branch with ⟨-, n1, gains⟩ | ⟨nf, -⟩
    · subst n1
      refine ⟨u, run, rested, date, pend, b, fun p => ?_⟩
      rw [LessonSys.step_fire (D := (gridOf θ z0 K).sys fire) hf, gains p, corr p]
    · exact absurd f nf

/-- **Uniqueness of the native lesson step.** With the next delivery strictly
after `rest`, *every* execution from the pulsed rest state that is complete
through `rest` ends at rest at the counts `step k S`, with `b` unchanged, one
FIRE date iff `fire k S`, and no emission otherwise. -/
theorem native_lesson_step_unique {θ ε level rest} {s : Snapshot 1} {S : Finset Port}
    {later : List (Delivery 1)} {z0 : Port → ℝ} {K : Port → ℕ}
    {fire : Counts → Finset Port → Bool} {k : Counts}
    (box : @PhysicalBox 1 θ ε) (config : BatchConfig θ level) (state : RestState θ s)
    (recovery : 7 / 100 ≤ s.x 0 .b ∧ s.x 0 .b ≤ 1 / 10)
    (capCount : ∀ p, Real.log ((θ 0).cap p) ≤ z0 p + K p * dose θ p)
    (cert : Certified (gridOf θ z0 K) level fire)
    (corr : Corr (gridOf θ z0 K) s k) (bdd : ∀ p, k p ≤ K p)
    (queue : s.pending = batchQueue s.time S.toList later) (wait : s.time + 24 ≤ rest)
    (laterDue : ∀ d ∈ later, rest < d.due)
    {v : Snapshot 1} (other : ParameterExecution θ (fun _ _ => []) s v)
    (complete : ParameterCompleteThrough other rest) :
    RestState θ v ∧ v.pending.Perm later ∧ v.x 0 .b = s.x 0 .b ∧
      Corr (gridOf θ z0 K) v (((gridOf θ z0 K).sys fire).step k S) ∧
      (fire k S = true → ∃ tf, other.emissionTimes 0 = [tf]) ∧
      (fire k S = false → other.emissions = []) := by
  have hv := gridOf_valid config capCount
  have U := Batch.Clip.native_batch_step_unique box config state recovery
    (Finset.nodup_toList S) queue wait laterDue other complete
  rw [Finset.toList_toFinset] at U
  obtain ⟨rested, perm, b, branch⟩ := U
  have drive := batchDrive_of_corr corr S
  refine ⟨rested, perm, b, ?_⟩
  cases hf : fire k S
  · have nf : ¬ BatchFires s S level :=
      not_batchFires_of_lt state (by rw [drive]; exact (cert k bdd S).2 hf)
    rcases branch with ⟨f, -⟩ | ⟨-, em, inS, outS⟩
    · exact absurd f nf
    refine ⟨fun p => ?_, by simp, fun _ => em⟩
    rw [LessonSys.step_silent (D := (gridOf θ z0 K).sys fire) hf]
    unfold LessonSys.write
    by_cases hp : p ∈ S
    · rw [inS p (Finset.mem_toList.2 hp), corr p]
      simp only [hp, ↓reduceIte]
      exact (gridOf θ z0 K).z_write hv p (bdd p) |>.trans rfl
    · rw [outS p (fun h => hp (Finset.mem_toList.1 h)), corr p]
      simp only [hp, ↓reduceIte]
  · have f : BatchFires s S level :=
      batchFires_of_le state (by rw [drive]; exact (cert k bdd S).1 hf)
    rcases branch with ⟨-, ⟨tf, times, -⟩, gains⟩ | ⟨nf, -⟩
    · refine ⟨fun p => ?_, fun _ => ⟨tf, times⟩, by simp⟩
      rw [LessonSys.step_fire (D := (gridOf θ z0 K).sys fire) hf, gains p, corr p]
    · exact absurd f nf

/-! ## 5. Lesson sequences -/

/-- The delivery queue of a schedule of lessons `(date, port set)`. -/
noncomputable def queueOf : List (ℝ × Finset Port) → List (Delivery 1)
  | [] => []
  | (t, S) :: r => batchQueue t S.toList (queueOf r)

/-- The date of the next lesson, or the end date. -/
def nextTime : List (ℝ × Finset Port) → ℝ → ℝ
  | [], e => e
  | (t, _) :: _, _ => t

/-- Lessons (and the end date) spaced by at least 24 time units. -/
def Spaced : List (ℝ × Finset Port) → ℝ → Prop
  | [], _ => True
  | (t, _) :: r, e => t + 24 ≤ nextTime r e ∧ Spaced r e

theorem due_ge : ∀ (sched : List (ℝ × Finset Port)) (e : ℝ), Spaced sched e →
    ∀ d ∈ queueOf sched, nextTime sched e ≤ d.due
  | [], _, _, d, hd => by simp [queueOf] at hd
  | (t, S) :: r, e, ⟨gap, sp⟩, d, hd => by
    simp only [queueOf, batchQueue, List.mem_append, List.mem_map] at hd
    rcases hd with ⟨p, -, rfl⟩ | hd
    · exact le_rfl
    · have := due_ge r e sp d hd
      simp only [nextTime]
      linarith

/-- **The native lesson run.** A spaced schedule of lessons, delivered to a
rested cell in the M1 regime whose gains sit on the grid at counts `k`,
realises the discrete lesson system step for step: the cell ends at rest at
the end date with an empty queue, `b` unchanged, gains at the counts
`runFrom k` of the lesson list, and exactly `firesAlong k` FIREs. -/
theorem native_lesson_run {θ ε level} {z0 : Port → ℝ} {K : Port → ℕ}
    {fire : Counts → Finset Port → Bool}
    (box : @PhysicalBox 1 θ ε) (config : BatchConfig θ level)
    (capCount : ∀ p, Real.log ((θ 0).cap p) ≤ z0 p + K p * dose θ p)
    (cert : Certified (gridOf θ z0 K) level fire) :
    ∀ (sched : List (ℝ × Finset Port)) (e : ℝ) (s : Snapshot 1) (k : Counts),
      RestState θ s → (7 / 100 ≤ s.x 0 .b ∧ s.x 0 .b ≤ 1 / 10) →
      Corr (gridOf θ z0 K) s k → (∀ p, k p ≤ K p) →
      Spaced sched e → s.time = nextTime sched e → s.pending = queueOf sched →
      ∃ u, Runs θ s u (((gridOf θ z0 K).sys fire).firesAlong k (sched.map Prod.snd)) ∧
        RestState θ u ∧ u.time = e ∧ u.pending = [] ∧ u.x 0 .b = s.x 0 .b ∧
        Corr (gridOf θ z0 K) u
          (((gridOf θ z0 K).sys fire).sys.runFrom k (sched.map Prod.snd))
  | [], e, s, k, state, _, corr, _, _, time, pend => by
    exact ⟨s, Runs.nil s, state, time, pend, rfl, corr⟩
  | (t, S) :: r, e, s, k, state, recovery, corr, bdd, ⟨gap, sp⟩, time, pend => by
    have time' : s.time = t := time
    have queue : s.pending = batchQueue s.time S.toList (queueOf r) := by
      rw [pend, time']; rfl
    obtain ⟨u₁, run₁, rested₁, date₁, pend₁, b₁, corr₁⟩ :=
      native_lesson_step (rest := nextTime r e) box config state recovery capCount cert corr
        bdd queue (by rw [time']; exact gap) (due_ge r e sp)
    have bdd₁ := LessonSys.bounded_step (D := (gridOf θ z0 K).sys fire) bdd S
    obtain ⟨u, run, rested, date, pend', b, corr'⟩ :=
      native_lesson_run box config capCount cert r e u₁ _ rested₁
        (by rw [b₁]; exact recovery) corr₁ bdd₁ sp date₁ pend₁
    refine ⟨u, ?_, rested, date, pend', by rw [b, b₁], corr'⟩
    exact run₁.append run

/-- From the grid origin (`Corr s 0`: every log-gain at `min (z0, log cap)`),
a spaced native schedule ends at the discrete `run` of its lesson list. -/
theorem native_lesson_history {θ ε level} {z0 : Port → ℝ} {K : Port → ℕ}
    {fire : Counts → Finset Port → Bool}
    (box : @PhysicalBox 1 θ ε) (config : BatchConfig θ level)
    (capCount : ∀ p, Real.log ((θ 0).cap p) ≤ z0 p + K p * dose θ p)
    (cert : Certified (gridOf θ z0 K) level fire)
    {sched : List (ℝ × Finset Port)} {e : ℝ} {s : Snapshot 1}
    (state : RestState θ s) (recovery : 7 / 100 ≤ s.x 0 .b ∧ s.x 0 .b ≤ 1 / 10)
    (origin : Corr (gridOf θ z0 K) s (fun _ => 0))
    (sp : Spaced sched e) (time : s.time = nextTime sched e) (pend : s.pending = queueOf sched) :
    ∃ u n, Runs θ s u n ∧ RestState θ u ∧ u.time = e ∧ u.pending = [] ∧
      u.x 0 .b = s.x 0 .b ∧
      Corr (gridOf θ z0 K) u (((gridOf θ z0 K).sys fire).sys.run (sched.map Prod.snd)) := by
  obtain ⟨u, run, h⟩ := native_lesson_run box config capCount cert sched e s _ state recovery
    origin (fun _ => Nat.zero_le _) sp time pend
  exact ⟨u, _, run, h⟩

/-- **Uniqueness of the native lesson run.** Every execution from the
scheduled rest state that is complete through the end date ends at rest,
observationally equal to the run of `native_lesson_run`: empty queue, `b`
unchanged, gains at the counts `runFrom k` of the lesson list, and exactly
`firesAlong k` FIREs. -/
theorem native_lesson_run_unique {θ ε level} {z0 : Port → ℝ} {K : Port → ℕ}
    {fire : Counts → Finset Port → Bool}
    (box : @PhysicalBox 1 θ ε) (config : BatchConfig θ level)
    (capCount : ∀ p, Real.log ((θ 0).cap p) ≤ z0 p + K p * dose θ p)
    (cert : Certified (gridOf θ z0 K) level fire)
    {sched : List (ℝ × Finset Port)} {e : ℝ} {s : Snapshot 1} {k : Counts}
    (state : RestState θ s) (recovery : 7 / 100 ≤ s.x 0 .b ∧ s.x 0 .b ≤ 1 / 10)
    (corr : Corr (gridOf θ z0 K) s k) (bdd : ∀ p, k p ≤ K p)
    (sp : Spaced sched e) (time : s.time = nextTime sched e) (pend : s.pending = queueOf sched)
    {v : Snapshot 1} (other : ParameterExecution θ (fun _ _ => []) s v)
    (complete : ParameterCompleteThrough other e) :
    RestState θ v ∧ v.pending = [] ∧ v.x 0 .b = s.x 0 .b ∧
      Corr (gridOf θ z0 K) v
        (((gridOf θ z0 K).sys fire).sys.runFrom k (sched.map Prod.snd)) ∧
      other.emissions.length =
        ((gridOf θ z0 K).sys fire).firesAlong k (sched.map Prod.snd) := by
  obtain ⟨u, ⟨ex, hex⟩, rested, date, pend', b, corr'⟩ :=
    native_lesson_run box config capCount cert sched e s k state recovery corr bdd sp time pend
  have done : ParameterCompleteThrough ex e :=
    date ▸ Batch.Clip.rest_complete config ex rested (fun d hd => by simp [pend'] at hd)
  have bounds := cell_threshold_bounds config.cell config.fire
  have h := ParameterExecution.observational_unique box bounds ex other state.physical done
    complete
  have obs := h.1
  refine ⟨rested.of_observational obs, ?_, by rw [← obs.values]; exact b,
    fun p => by rw [← obs.values]; exact corr' p, by rw [← h.2.length_eq, hex]⟩
  have := obs.pending
  rw [pend'] at this
  exact List.Perm.nil_eq this |>.symm

end RecursiveLearning.Native.Lesson
