import Training.NativeLessonOn
import Training.NativeLessonT2

/-! # Native designs for the cells of the M3 gadget, certified by interval checks

A `Design` is a nominal native cell: rational birth gains `g` and cap counts `K` on the three
native ports; dose `3/5`, cap `4` and FIRE level `1`, as in M2's nominal design
(`NativeLessonNominal`). Its fire predicate is score-threshold firing at `thrOf 1`.

For a design, three finite checks are stated as decidable propositions and proved by
`decide +kernel` for each concrete design:

* `MarginCheck`: at **every** bounded grid point (`k ≤ K`) and for every port set, the rational
  score enclosure is robustly above (`903/1000 ≤ lo·11/20`) or robustly below
  (`hi·56/100 < 8969/10000`) the native window. These are exactly T2's constants.
* `CapCheck`: `cap_hi ≤ g_lo·e_lo^K` (certified cap counts).
* `TableCheck θ occ`: on every occurring (state, pulsed set) pair of the table `occ` (states
  bounded by `1`), the robust side is the side of the linear `θ`-threshold.

From them:

* `Design.boxMargin`: **every device of the ±0.3 % box** whose birth gains are within ±0.3 % of
  the design has certified cap counts `K` and certifies the design's fire predicate (the
  analogue of `t2BoxMargin`); hence `Design.box_realises` (the analogue of
  `box_realises_nominal`): every such device realises the discrete system `D.sys` step for step.
* `Design.netMatchOn`: `NetMatchOn D.sys θ 1 {k ≤ 1} (occA occ)`: the design matches
  `cellNet θ 1` on the occurring pairs.

The concrete designs (`raceDesign`, `unitDesign`, `orDesign`) are at the end. -/

namespace RecursiveLearning.Native.Lesson
open KernelR.Hybrid Set RecursiveLearning.Native RecursiveLearning.Native.Batch

/-- A nominal native cell: birth gains and cap counts. -/
structure Design where
  g : Port → ℚ
  K : Port → ℕ

namespace Design

variable (D : Design)

def gLo (p : Port) : ℚ := D.g p * (997 / 1000)
def gHi (p : Port) : ℚ := D.g p * (1003 / 1000)
/-- Lower enclosure of the grid term of port `p` after `j` doses. -/
def LQ (p : Port) (j : ℕ) : ℚ := min (D.gLo p * ELo ^ j) capLo
/-- Upper enclosure of the grid term of port `p` after `j` doses. -/
def UQ (p : Port) (j : ℕ) : ℚ := min (D.gHi p * EHi ^ j) capHi

/-- Score enclosures, for a port set given by membership bits. -/
def loB (j0 j1 j2 : ℕ) (b0 b1 b2 : Bool) : ℚ :=
  (if b0 then D.LQ 0 j0 else 0) + (if b1 then D.LQ 1 j1 else 0) + (if b2 then D.LQ 2 j2 else 0)
def hiB (j0 j1 j2 : ℕ) (b0 b1 b2 : Bool) : ℚ :=
  (if b0 then D.UQ 0 j0 else 0) + (if b1 then D.UQ 1 j1 else 0) + (if b2 then D.UQ 2 j2 else 0)

/-- Robust fire / robust silence (T2's constants). -/
def rfB (j0 j1 j2 : ℕ) (b0 b1 b2 : Bool) : Bool :=
  decide (903 / 1000 ≤ D.loB j0 j1 j2 b0 b1 b2 * (11 / 20))
def rsB (j0 j1 j2 : ℕ) (b0 b1 b2 : Bool) : Bool :=
  decide (D.hiB j0 j1 j2 b0 b1 b2 * (56 / 100) < 8969 / 10000)

/-- Every bounded grid point is robustly on one side. -/
def MarginCheck : Prop :=
  ∀ j0 : Fin (D.K 0 + 1), ∀ j1 : Fin (D.K 1 + 1), ∀ j2 : Fin (D.K 2 + 1), ∀ b0 b1 b2 : Bool,
    (D.rfB j0 j1 j2 b0 b1 b2 || D.rsB j0 j1 j2 b0 b1 b2) = true

/-- Certified cap counts and positive gains. -/
def CapCheck : Prop := ∀ p : Port, 0 < D.g p ∧ capHi ≤ D.gLo p * ELo ^ D.K p

/-- A table of occurring (state, pulsed set) pairs, by counts and membership bits. -/
abbrev Occ := ℕ → ℕ → ℕ → Bool → Bool → Bool → Bool

/-- The linear count of a pulsed set given by bits. -/
def bitSum (j0 j1 j2 : ℕ) (b0 b1 b2 : Bool) : ℕ :=
  (if b0 then j0 else 0) + (if b1 then j1 else 0) + (if b2 then j2 else 0)

/-- On every occurring pair (counts `≤ 1`, non-empty pulsed set), the robust side is the side
of the linear threshold `θ`. -/
def TableCheck (θ : ℕ) (occ : Occ) : Prop :=
  ∀ j0 j1 j2 : Fin 2, ∀ b0 b1 b2 : Bool, occ j0 j1 j2 b0 b1 b2 = true →
    (b0 || b1 || b2) = true →
    (if θ ≤ bitSum j0 j1 j2 b0 b1 b2 then D.rfB j0 j1 j2 b0 b1 b2
      else D.rsB j0 j1 j2 b0 b1 b2) = true

/-- The occurring pulsed sets at a state. -/
def occA (occ : Occ) (k : Counts) : Set (Finset Port) :=
  {S | occ (k 0) (k 1) (k 2) ((0 : Port) ∈ S) ((1 : Port) ∈ S) ((2 : Port) ∈ S) = true}

/-- The nominal grid: dose `3/5`, cap `4`. -/
noncomputable def grid : Grid :=
  ⟨fun p => Real.log (D.g p), fun _ => 3 / 5, fun _ => Real.log 4, D.K⟩

/-- The discrete system of the design (FIRE level `1`). -/
noncomputable def sys : LessonSys := D.grid.sys (D.grid.scoreFire (thrOf 1))

variable {D}

theorem gLo_nonneg (hc : D.CapCheck) (p : Port) : 0 ≤ D.gLo p := by
  have := (hc p).1; unfold gLo; positivity

/-- Termwise enclosure of a grid. -/
def Encl (c : Grid) : Prop :=
  ∀ p j, ((D.LQ p j : ℚ) : ℝ) ≤ Real.exp (c.z p j) ∧ Real.exp (c.z p j) ≤ ((D.UQ p j : ℚ) : ℝ)

theorem LQ_nonneg (hc : D.CapCheck) (p : Port) (j : ℕ) : 0 ≤ D.LQ p j := by
  unfold LQ
  exact le_min (mul_nonneg (gLo_nonneg hc p) (pow_nonneg (by norm_num [ELo]) _))
    capLo_nonneg

theorem cast_ite (b : Bool) (x : ℚ) :
    (((if b then x else 0 : ℚ)) : ℝ) = if b then (x : ℝ) else 0 := by
  split_ifs <;> simp

/-- Score enclosure from termwise enclosures. -/
theorem score_encl {c : Grid} (he : D.Encl c) (k : Counts) (S : Finset Port) :
    ((D.loB (k 0) (k 1) (k 2) ((0 : Port) ∈ S) ((1 : Port) ∈ S) ((2 : Port) ∈ S) : ℚ) : ℝ) ≤
        c.score k S ∧
      c.score k S ≤
        ((D.hiB (k 0) (k 1) (k 2) ((0 : Port) ∈ S) ((1 : Port) ∈ S) ((2 : Port) ∈ S) : ℚ) : ℝ) := by
  unfold Grid.score loB hiB
  rw [sum_three S (fun p => Real.exp (c.z p (k p)))]
  push_cast [cast_ite]
  have h0 := he 0 (k 0); have h1 := he 1 (k 1); have h2 := he 2 (k 2)
  constructor
  · gcongr <;> split_ifs <;> simp_all
  · gcongr <;> split_ifs <;> simp_all

theorem lo_nonneg (hc : D.CapCheck) (j0 j1 j2 : ℕ) (b0 b1 b2 : Bool) :
    0 ≤ D.loB j0 j1 j2 b0 b1 b2 := by
  unfold loB
  have := LQ_nonneg hc 0 j0; have := LQ_nonneg hc 1 j1; have := LQ_nonneg hc 2 j2
  split_ifs <;> linarith

/-- A robustly firing case fires at every FIRE level `≤ 1003/1000` of the M1 window. -/
theorem lift_fire {c : Grid} (hc : D.CapCheck) (he : D.Encl c) {k : Counts} {S : Finset Port}
    (h : D.rfB (k 0) (k 1) (k 2) ((0 : Port) ∈ S) ((1 : Port) ∈ S) ((2 : Port) ∈ S) = true) :
    903 / 1000 ≤ c.score k S * response 1 := by
  simp only [rfB, decide_eq_true_eq] at h
  have hq := (Rat.cast_le (K := ℝ)).2 h
  push_cast at hq
  have := (score_encl he k S).1
  have := lo_nonneg hc (k 0) (k 1) (k 2) ((0 : Port) ∈ S) ((1 : Port) ∈ S) ((2 : Port) ∈ S)
  have l0 : (0 : ℝ) ≤ ((D.loB (k 0) (k 1) (k 2) ((0 : Port) ∈ S) ((1 : Port) ∈ S)
    ((2 : Port) ∈ S) : ℚ) : ℝ) := by exact_mod_cast this
  have R1 := response_one_lower
  nlinarith

/-- A robustly silent case is silent at every FIRE level `≥ 997/1000`, with M1's window. -/
theorem lift_silent {c : Grid} (hc : D.CapCheck) (he : D.Encl c) {k : Counts} {S : Finset Port}
    (h : D.rsB (k 0) (k 1) (k 2) ((0 : Port) ∈ S) ((1 : Port) ∈ S) ((2 : Port) ∈ S) = true) :
    c.score k S * response 1 < 8969 / 10000 := by
  simp only [rsB, decide_eq_true_eq] at h
  have hq := (Rat.cast_lt (K := ℝ)).2 h
  push_cast at hq
  have e := score_encl he k S
  have := lo_nonneg hc (k 0) (k 1) (k 2) ((0 : Port) ∈ S) ((1 : Port) ∈ S) ((2 : Port) ∈ S)
  have l0 : (0 : ℝ) ≤ ((D.loB (k 0) (k 1) (k 2) ((0 : Port) ∈ S) ((1 : Port) ∈ S)
    ((2 : Port) ∈ S) : ℚ) : ℝ) := by exact_mod_cast this
  have R2 := response_one_upper
  have R0 := response_one_pos
  have t0 : 0 ≤ c.score k S := le_trans l0 e.1
  nlinarith [e.2]

/-- The design's own grid is enclosed. -/
theorem grid_encl (hc : D.CapCheck) : D.Encl D.grid := by
  intro p j
  have gp := (hc p).1
  have g : ((D.gLo p : ℚ) : ℝ) ≤ Real.exp (Real.log (D.g p)) ∧
      Real.exp (Real.log (D.g p)) ≤ ((D.gHi p : ℚ) : ℝ) := by
    have gp' : (0 : ℝ) < (D.g p : ℝ) := by exact_mod_cast gp
    rw [Real.exp_log gp']
    unfold gLo gHi; push_cast
    constructor <;> nlinarith
  have c : ((capLo : ℚ) : ℝ) ≤ Real.exp (Real.log 4) ∧ Real.exp (Real.log 4) ≤ ((capHi : ℚ) : ℝ) := by
    rw [Real.exp_log (by norm_num)]; simp only [capLo, capHi]; push_cast
    constructor <;> norm_num
  exact term_bounds (gLo_nonneg hc p) g
    (exp_d_bounds (show (597 / 1000 : ℝ) ≤ 3 / 5 by norm_num) (show (3 / 5 : ℝ) ≤ 603 / 1000 by norm_num)) c j

/-- The nominal decision on a robust case. -/
theorem fire_of_rf (hc : D.CapCheck) {k : Counts} {S : Finset Port}
    (h : D.rfB (k 0) (k 1) (k 2) ((0 : Port) ∈ S) ((1 : Port) ∈ S) ((2 : Port) ∈ S) = true) :
    D.sys.fire k S = true := by
  have n := lift_fire hc (grid_encl hc) h
  have R0 := response_one_pos
  change decide (thrOf 1 ≤ D.grid.score k S) = true
  rw [decide_eq_true_eq]
  unfold thrOf; rw [div_le_iff₀ R0]; linarith

theorem silent_of_rs (hc : D.CapCheck) {k : Counts} {S : Finset Port}
    (h : D.rsB (k 0) (k 1) (k 2) ((0 : Port) ∈ S) ((1 : Port) ∈ S) ((2 : Port) ∈ S) = true) :
    D.sys.fire k S = false := by
  have n := lift_silent hc (grid_encl hc) h
  have R0 := response_one_pos
  change decide (thrOf 1 ≤ D.grid.score k S) = false
  rw [decide_eq_false_iff_not]
  unfold thrOf; rw [div_le_iff₀ R0]; intro h; linarith

theorem bitSum_eq (k : Counts) (S : Finset Port) :
    bitSum (k 0) (k 1) (k 2) ((0 : Port) ∈ S) ((1 : Port) ∈ S) ((2 : Port) ∈ S) =
      ∑ p ∈ S, k p := by
  rw [sum_three S k]; unfold bitSum; simp only [decide_eq_true_eq]

/-- **The design matches `cellNet θ 1` on its occurring pairs.** -/
theorem netMatchOn {θ : ℕ} {occ : Occ} (hθ : θ ≤ 1) (hc : D.CapCheck) (hK : ∀ p, 1 ≤ D.K p)
    (tab : D.TableCheck θ occ) :
    NetMatchOn D.sys θ 1 {k | ∀ p, k p ≤ 1} (occA occ) := by
  refine NetMatchOn.of_fire hθ hK (fun _ hk => hk) fun k hk S hS ne => ?_
  have b : ∀ p, k p < 2 := fun p => by have := hk p; omega
  have t := tab ⟨k 0, b 0⟩ ⟨k 1, b 1⟩ ⟨k 2, b 2⟩ ((0 : Port) ∈ S) ((1 : Port) ∈ S)
    ((2 : Port) ∈ S) hS (by
      obtain ⟨p, hp⟩ := ne
      fin_cases p <;> simp_all)
  simp only [bitSum_eq] at t
  split_ifs at t with h
  · exact ⟨fun _ => h, fun _ => fire_of_rf hc t⟩
  · rw [silent_of_rs hc t]; exact ⟨fun e => Bool.noConfusion e, fun e => absurd e h⟩

/-- The device's birth gains lie in the enclosure. -/
theorem gain_bounds' {p : Port} {x : ℝ} (h : InRelativeBox (3 / 1000) (D.g p : ℝ) x) :
    ((D.gLo p : ℚ) : ℝ) ≤ x ∧ x ≤ ((D.gHi p : ℚ) : ℝ) := by
  obtain ⟨h1, h2⟩ := h
  unfold gLo gHi; push_cast
  constructor <;> linarith

/-- **Box margin for a design** (the analogue of `t2BoxMargin`). Every device of the ±0.3 % box
whose birth gains are within ±0.3 % of the design has certified cap counts `D.K` and certifies the
design's fire predicate, at its own FIRE level. -/
theorem boxMargin (hc : D.CapCheck) (hm : D.MarginCheck) {θ : Fin 1 → Parameters} {level : ℝ}
    {z0 : Port → ℝ} (box : @PhysicalBox 1 θ (3 / 1000))
    (lv : InRelativeBox (3 / 1000) 1 level)
    (thr : ∀ p, InRelativeBox (3 / 1000) (2 / 25) ((θ 0).thresholds.error p) ∧
      InRelativeBox (3 / 1000) (1 / 200) ((θ 0).thresholds.auxReady p))
    (gains : ∀ p, InRelativeBox (3 / 1000) (D.g p : ℝ) (Real.exp (z0 p))) :
    (∀ p, Real.log ((θ 0).cap p) ≤ z0 p + D.K p * dose θ p) ∧
      Certified (gridOf θ z0 D.K) level D.sys.fire := by
  have dB : ∀ p, 597 / 1000 ≤ dose θ p ∧ dose θ p ≤ 603 / 1000 := by
    intro p
    obtain ⟨⟨e1, e2⟩, ⟨a1, a2⟩⟩ := thr p
    unfold dose
    constructor <;> linarith
  have devE : D.Encl (gridOf θ z0 D.K) := by
    intro p j
    have c : InRelativeBox (3 / 1000) 4 (Real.exp (Real.log ((θ 0).cap p))) := by
      rw [Real.exp_log (box.cap_positive 0 p)]; exact (box.2 0 p).1
    exact term_bounds (gLo_nonneg hc p) (gain_bounds' (gains p))
      (exp_d_bounds (dB p).1 (dB p).2) (cap_bounds c) j
  refine ⟨fun p => ?_, ?_⟩
  · have hcap := (cap_bounds (box.2 0 p).1).2
    have hg := (gain_bounds' (gains p)).1
    have hd := (exp_d_bounds (dB p).1 (dB p).2).1
    rw [← Real.exp_le_exp, Real.exp_log (box.cap_positive 0 p), Real.exp_add,
      Real.exp_nat_mul]
    have E0 : (0 : ℝ) ≤ ((ELo : ℚ) : ℝ) := by simp [ELo]; norm_num
    have pw := pow_le_pow_left₀ E0 hd (D.K p)
    have g0 : (0 : ℝ) ≤ ((D.gLo p : ℚ) : ℝ) := by exact_mod_cast gLo_nonneg hc p
    have key : ((capHi : ℚ) : ℝ) ≤ ((D.gLo p : ℚ) : ℝ) * ((ELo : ℚ) : ℝ) ^ D.K p := by
      exact_mod_cast (hc p).2
    calc (θ 0).cap p ≤ _ := hcap
      _ ≤ _ := key
      _ ≤ _ := mul_le_mul hg pw (pow_nonneg E0 _) (Real.exp_pos _).le
  · intro k hk S
    have b : ∀ p, k p < D.K p + 1 := fun p => by
      have := hk p; change k p ≤ D.K p at this; omega
    have m := hm ⟨k 0, b 0⟩ ⟨k 1, b 1⟩ ⟨k 2, b 2⟩ ((0 : Port) ∈ S) ((1 : Port) ∈ S)
      ((2 : Port) ∈ S)
    obtain ⟨l1, l2⟩ := lv
    simp only [Bool.or_eq_true] at m
    rcases m with c | c
    · have d := lift_fire hc devE c
      change 903 / 1000 ≤ (gridOf θ z0 D.K).score k S * response 1 at d
      rw [fire_of_rf hc c]
      exact ⟨fun _ => by linarith, fun h => Bool.noConfusion h⟩
    · have d := lift_silent hc devE c
      change (gridOf θ z0 D.K).score k S * response 1 < 8969 / 10000 at d
      rw [silent_of_rs hc c]
      exact ⟨fun h => Bool.noConfusion h, fun _ => by linarith⟩

theorem sys_eq {θ : Fin 1 → Parameters} {z0 : Port → ℝ} :
    (gridOf θ z0 D.K).sys D.sys.fire = D.sys := rfl

/-- **Every device of the box realises the design's discrete system** (the analogue of
`box_realises_nominal`): a spaced schedule from the grid origin ends at rest with the gains of
`D.sys.sys.run` of the lesson list, after `D.sys.firesAlong` FIREs, with `b` unchanged. -/
theorem box_realises (hc : D.CapCheck) (hm : D.MarginCheck) {θ : Fin 1 → Parameters}
    {level : ℝ} {z0 : Port → ℝ} (box : @PhysicalBox 1 θ (3 / 1000)) (config : BatchConfig θ level)
    (lv : InRelativeBox (3 / 1000) 1 level)
    (thr : ∀ p, InRelativeBox (3 / 1000) (2 / 25) ((θ 0).thresholds.error p) ∧
      InRelativeBox (3 / 1000) (1 / 200) ((θ 0).thresholds.auxReady p))
    (gains : ∀ p, InRelativeBox (3 / 1000) (D.g p : ℝ) (Real.exp (z0 p)))
    {sched : List (ℝ × Finset Port)} {e : ℝ} {s : Snapshot 1}
    (state : RestState θ s) (recovery : 7 / 100 ≤ s.x 0 .b ∧ s.x 0 .b ≤ 1 / 10)
    (origin : Corr (gridOf θ z0 D.K) s (fun _ => 0))
    (sp : Spaced sched e) (time : s.time = nextTime sched e) (pend : s.pending = queueOf sched) :
    ∃ u, Runs θ s u (D.sys.firesAlong (fun _ => 0) (sched.map Prod.snd)) ∧
      RestState θ u ∧ u.time = e ∧ u.pending = [] ∧ u.x 0 .b = s.x 0 .b ∧
      Corr (gridOf θ z0 D.K) u (D.sys.sys.run (sched.map Prod.snd)) := by
  obtain ⟨capCount, cert⟩ := boxMargin hc hm box lv thr gains
  exact native_lesson_run box config capCount cert sched e s _ state recovery origin
    (fun _ => Nat.zero_le _) sp time pend

end Design

/-! ## The three designs of the gadget -/

/-- **Race cell** `R(i,v)`, ports `rL ↦ 0`, `rC ↦ 1`, `rW ↦ 2`: birth gains `(43/100, 1, 1)`,
cap counts `(4, 3, 3)`. -/
def raceDesign : Design :=
  ⟨fun p => if p = 0 then 43 / 100 else 1, fun p => if p = 0 then 4 else 3⟩

/-- **Detector and readout cells** `D(j,y)` (`dP ↦ 0`, `dQ ↦ 1`, slot `2` unused) and `O(j)`
(`oZ(j,true) ↦ 0`, `oZ(j,false) ↦ 1`, `oE ↦ 2`): birth gains `6/5`, cap counts `3`. -/
def unitDesign : Design := ⟨fun _ => 6 / 5, fun _ => 3⟩

/-- **`θ = 0` OR cells** `U'`, `U` and tree nodes: birth gains `2` (every port fires alone at
birth), cap counts `2`. -/
def orDesign : Design := ⟨fun _ => 2, fun _ => 2⟩

/-- The race table: the four pulsed sets `{rL,rC}`, `{rC}`, `{rL,rW}`, `{rW}`, any state. -/
def raceOcc : Design.Occ := fun _ _ _ b0 b1 b2 =>
  (b0 && b1 && !b2) || (!b0 && b1 && !b2) || (b0 && !b1 && b2) || (!b0 && !b1 && b2)

/-- The detector table (`dP = 0`, `dQ = 1`): slot `2` never pulsed; and either `dQ = 1`, or
`dP = 0` and `dP` not pulsed. -/
def detOcc : Design.Occ := fun j0 j1 _ b0 _ b2 =>
  !b2 && (decide (j1 = 1) || (decide (j0 = 0) && !b0))

/-- The readout table (`oZT = 0`, `oZF = 1`, `oE = 2`): a pulsed guard at `0` comes alone with
both `oZ` at `0`; `{oZT, oZF}` without the guard comes with one `oZ` at `1`. -/
def readOcc : Design.Occ := fun j0 j1 j2 b0 b1 b2 =>
  (!b2 || decide (j2 = 1) || (!b0 && !b1 && decide (j0 = 0) && decide (j1 = 0))) &&
    (!(b0 && b1 && !b2) || decide (j0 = 1) || decide (j1 = 1))

/-- The `θ = 0` table: everything. -/
def orOcc : Design.Occ := fun _ _ _ _ _ _ => true

set_option maxRecDepth 100000

theorem raceDesign_cap : raceDesign.CapCheck := by
  unfold Design.CapCheck; decide +kernel
theorem unitDesign_cap : unitDesign.CapCheck := by
  unfold Design.CapCheck; decide +kernel
theorem orDesign_cap : orDesign.CapCheck := by
  unfold Design.CapCheck; decide +kernel

theorem raceDesign_margin : raceDesign.MarginCheck := by
  unfold Design.MarginCheck; decide +kernel
theorem unitDesign_margin : unitDesign.MarginCheck := by
  unfold Design.MarginCheck; decide +kernel
theorem orDesign_margin : orDesign.MarginCheck := by
  unfold Design.MarginCheck; decide +kernel

theorem raceDesign_table : raceDesign.TableCheck 1 raceOcc := by
  unfold Design.TableCheck; decide +kernel
theorem unitDesign_det_table : unitDesign.TableCheck 1 detOcc := by
  unfold Design.TableCheck; decide +kernel
theorem unitDesign_read_table : unitDesign.TableCheck 1 readOcc := by
  unfold Design.TableCheck; decide +kernel
theorem orDesign_table : orDesign.TableCheck 0 orOcc := by
  unfold Design.TableCheck; decide +kernel

theorem raceDesign_K : ∀ p, 1 ≤ raceDesign.K p := by decide
theorem unitDesign_K : ∀ p, 1 ≤ unitDesign.K p := by decide
theorem orDesign_K : ∀ p, 1 ≤ orDesign.K p := by decide

/-- **Race cell: `NetMatchOn`** on its table (in fact on all states bounded by `1`). -/
theorem race_netMatchOn :
    NetMatchOn raceDesign.sys 1 1 {k | ∀ p, k p ≤ 1} (Design.occA raceOcc) :=
  Design.netMatchOn le_rfl raceDesign_cap raceDesign_K raceDesign_table

/-- **Detector cell: `NetMatchOn`** on its table. -/
theorem det_netMatchOn :
    NetMatchOn unitDesign.sys 1 1 {k | ∀ p, k p ≤ 1} (Design.occA detOcc) :=
  Design.netMatchOn le_rfl unitDesign_cap unitDesign_K unitDesign_det_table

/-- **Readout cell: `NetMatchOn`** on its table. -/
theorem read_netMatchOn :
    NetMatchOn unitDesign.sys 1 1 {k | ∀ p, k p ≤ 1} (Design.occA readOcc) :=
  Design.netMatchOn le_rfl unitDesign_cap unitDesign_K unitDesign_read_table

/-- **`θ = 0` cells: `NetMatchOn`** everywhere (bounded by `1`). -/
theorem or_netMatchOn :
    NetMatchOn orDesign.sys 0 1 {k | ∀ p, k p ≤ 1} (Design.occA orOcc) :=
  Design.netMatchOn (Nat.zero_le _) orDesign_cap orDesign_K orDesign_table

end RecursiveLearning.Native.Lesson
