import Training.NativeLessonNominal

/-! # M2: the ±0.3 % box margin, proved (`t2BoxMargin`)

This file closes `T2BoxMargin` by a certified interval check.

* **One rational enclosure per (port, count).** Each grid term
  `e^{min (z0 + j·d) (log cap)} = min (g0·(e^d)^j) cap` lies in
  `[LQ p j, UQ p j]`, for every device of the box and for the nominal design:
  - `LQ p j = min (gLo p · ELo^j) capLo` and `UQ p j = min (gHi p · EHi^j) capHi`;
  - `g0 ∈ nominalGain·[0.997, 1.003]`;
  - `e^d ∈ [1.816, 1.828]`, since `d ∈ [0.597, 0.603]` brackets `8·(error − auxReady)` over the box and the nominal `3/5` (`exp_bracket_10`);
  - `cap ∈ 4·[0.997, 1.003]`.

  Soundness: `term_bounds`.
* **`response 1 ∈ [11/20, 56/100]`** (`response_one_lower`, `response_one_upper`).
* **The finite check `check`.** It runs over 6·4·6 count vectors × 8 port sets, given by membership bits. Each case has either `903/1000 ≤ lo·11/20` (it fires robustly) or `hi·56/100 < 8969/10000` (it is robustly silent). It is a closed `Bool` computation over `ℚ`, proved by `decide`.
* **Lifting** (`case_real`). `903/1000` covers FIRE levels up to `1.003`. `8969/10000 = 0.997 − 1/10 − 1/10000` covers levels down to `0.997` and the M1 window. The nominal decision `thrOf 1 ≤ score` sits between the two, because `9/10 ∈ (0.8969, 0.903)`. So every device fires exactly where the nominal predicate does. -/

namespace RecursiveLearning.Native.Lesson
open KernelR.Hybrid Set RecursiveLearning.Native RecursiveLearning.Native.Batch

/-! ## 1. Rational enclosures -/

/-- Lower and upper birth gains in the box. -/
def gLo (p : Port) : ℚ := if p = 1 then 6 / 5 * (997 / 1000) else 3 / 10 * (997 / 1000)
def gHi (p : Port) : ℚ := if p = 1 then 6 / 5 * (1003 / 1000) else 3 / 10 * (1003 / 1000)
/-- Enclosure of `e^d` over the box. -/
def ELo : ℚ := 1816 / 1000
def EHi : ℚ := 1828 / 1000
/-- Enclosure of the cap. -/
def capLo : ℚ := 4 * (997 / 1000)
def capHi : ℚ := 4 * (1003 / 1000)

/-- Lower enclosure of the grid term of port `p` after `j` doses. -/
def LQ (p : Port) (j : ℕ) : ℚ := min (gLo p * ELo ^ j) capLo
/-- Upper enclosure of the grid term of port `p` after `j` doses. -/
def UQ (p : Port) (j : ℕ) : ℚ := min (gHi p * EHi ^ j) capHi

/-- One case of the check: counts `j`, port set given by its membership bits. -/
def caseOK (j0 j1 j2 : ℕ) (b0 b1 b2 : Bool) : Bool :=
  let lo := (if b0 then LQ 0 j0 else 0) + (if b1 then LQ 1 j1 else 0) +
    (if b2 then LQ 2 j2 else 0)
  let hi := (if b0 then UQ 0 j0 else 0) + (if b1 then UQ 1 j1 else 0) +
    (if b2 then UQ 2 j2 else 0)
  decide (903 / 1000 ≤ lo * (11 / 20)) || decide (hi * (56 / 100) < 8969 / 10000)

set_option maxRecDepth 100000 in
/-- **The certified finite check**: all 6·4·6·8 = 1152 cases. -/
theorem check : ∀ j0 : Fin 6, ∀ j1 : Fin 4, ∀ j2 : Fin 6, ∀ b0 b1 b2 : Bool,
    caseOK j0 j1 j2 b0 b1 b2 = true := by
  decide +kernel

/-! ## 2. Soundness of the enclosures -/

theorem response_one_upper : response 1 ≤ 56 / 100 := by
  have expBound : Real.exp (-(1 / 2 : ℝ)) ∈ Icc (606530 / 1000000 : ℝ) (606531 / 1000000) :=
    exp_bracket_10 (by norm_num) (by norm_num [Finset.sum_range_succ])
  unfold response
  rw [mul_one, mul_one, exp_neg_a]
  have r := response_ratio_bounds
  have h := mul_le_mul r.2 (sub_le_sub_right expBound.2 (1 / 4)) (by linarith [expBound.1])
    (by norm_num)
  linarith

theorem exp_d_bounds {d : ℝ} (h1 : 597 / 1000 ≤ d) (h2 : d ≤ 603 / 1000) :
    ((ELo : ℚ) : ℝ) ≤ Real.exp d ∧ Real.exp d ≤ ((EHi : ℚ) : ℝ) := by
  have lo : Real.exp (597 / 1000 : ℝ) ∈ Icc (1816 / 1000 : ℝ) 2 :=
    exp_bracket_10 (by norm_num [abs_of_pos]) (by norm_num [Finset.sum_range_succ])
  have hi : Real.exp (603 / 1000 : ℝ) ∈ Icc (1 : ℝ) (1828 / 1000) :=
    exp_bracket_10 (by norm_num [abs_of_pos]) (by norm_num [Finset.sum_range_succ])
  simp only [ELo, EHi]
  push_cast
  exact ⟨lo.1.trans (Real.exp_le_exp.2 h1), (Real.exp_le_exp.2 h2).trans hi.2⟩

/-- **Soundness of one enclosure.** -/
theorem term_bounds {z0 d lc : ℝ} {gl gh cl ch : ℚ} (hgl : 0 ≤ gl)
    (hg : (gl : ℝ) ≤ Real.exp z0 ∧ Real.exp z0 ≤ gh)
    (hd : ((ELo : ℚ) : ℝ) ≤ Real.exp d ∧ Real.exp d ≤ ((EHi : ℚ) : ℝ))
    (hc : (cl : ℝ) ≤ Real.exp lc ∧ Real.exp lc ≤ ch) (j : ℕ) :
    ((min (gl * ELo ^ j) cl : ℚ) : ℝ) ≤ Real.exp (min (z0 + j * d) lc) ∧
      Real.exp (min (z0 + j * d) lc) ≤ ((min (gh * EHi ^ j) ch : ℚ) : ℝ) := by
  have e : Real.exp (min (z0 + j * d) lc) = min (Real.exp z0 * Real.exp d ^ j) (Real.exp lc) := by
    rw [Real.exp_monotone.map_min, Real.exp_add, Real.exp_nat_mul]
  rw [e]
  have E0 : (0 : ℝ) ≤ ((ELo : ℚ) : ℝ) := by simp [ELo]; norm_num
  have gl0 : (0 : ℝ) ≤ (gl : ℝ) := by exact_mod_cast hgl
  push_cast
  constructor
  · exact min_le_min (mul_le_mul hg.1 (pow_le_pow_left₀ E0 hd.1 j) (pow_nonneg E0 j)
      (Real.exp_pos _).le) hc.1
  · exact min_le_min (mul_le_mul hg.2 (pow_le_pow_left₀ (Real.exp_pos _).le hd.2 j)
      (pow_nonneg (Real.exp_pos _).le j) (gl0.trans hg.1 |>.trans hg.2)) hc.2

theorem gLo_nonneg (p : Port) : 0 ≤ gLo p := by unfold gLo; split_ifs <;> norm_num

theorem capLo_nonneg : 0 ≤ capLo := by unfold capLo; norm_num

/-- The nominal gain lies in its box. -/
theorem gain_bounds {p : Port} {x : ℝ} (h : InRelativeBox (3 / 1000) (nominalGain p) x) :
    ((gLo p : ℚ) : ℝ) ≤ x ∧ x ≤ ((gHi p : ℚ) : ℝ) := by
  obtain ⟨h1, h2⟩ := h
  unfold gLo gHi
  unfold nominalGain at h1 h2
  split_ifs at h1 h2 ⊢ <;> push_cast <;> constructor <;> linarith

theorem nominalGain_pos (p : Port) : 0 < nominalGain p := by
  unfold nominalGain; split_ifs <;> norm_num

theorem cap_bounds {x : ℝ} (h : InRelativeBox (3 / 1000) 4 x) :
    ((capLo : ℚ) : ℝ) ≤ x ∧ x ≤ ((capHi : ℚ) : ℝ) := by
  obtain ⟨h1, h2⟩ := h
  simp only [capLo, capHi]; push_cast
  constructor <;> linarith

/-- The Finset sum over `Fin 3` as three membership-guarded terms. -/
theorem sum_three {R : Type*} [AddCommMonoid R] (S : Finset Port) (f : Port → R) :
    ∑ p ∈ S, f p = (if (0 : Port) ∈ S then f 0 else 0) + (if (1 : Port) ∈ S then f 1 else 0) +
      (if (2 : Port) ∈ S then f 2 else 0) := by
  have e : S = Finset.univ.filter (· ∈ S) := by ext; simp
  conv_lhs => rw [e]
  rw [Finset.sum_filter, Fin.sum_univ_three]

/-! ## 3. Lifting the check to the reals -/

/-- Lower and upper rational score enclosures of a lesson at counts `k`. -/
def loQ (k : Counts) (S : Finset Port) : ℚ := ∑ p ∈ S, LQ p (k p)
def hiQ (k : Counts) (S : Finset Port) : ℚ := ∑ p ∈ S, UQ p (k p)

/-- **The check at one bounded grid point.** -/
theorem case_rat (k : Counts) (hk : ∀ p, k p ≤ nominalK p) (S : Finset Port) :
    (903 / 1000 : ℝ) ≤ ((loQ k S : ℚ) : ℝ) * (11 / 20) ∨
      ((hiQ k S : ℚ) : ℝ) * (56 / 100) < 8969 / 10000 := by
  have k0 : k 0 < 6 := by have := hk 0; simp [nominalK] at this; omega
  have k1 : k 1 < 4 := by have := hk 1; simp [nominalK] at this; omega
  have k2 : k 2 < 6 := by have := hk 2; simp [nominalK] at this; omega
  have c := check ⟨k 0, k0⟩ ⟨k 1, k1⟩ ⟨k 2, k2⟩ (decide ((0 : Port) ∈ S))
    (decide ((1 : Port) ∈ S)) (decide ((2 : Port) ∈ S))
  simp only [caseOK, Bool.or_eq_true, decide_eq_true_eq] at c
  rw [← sum_three S (fun p => LQ p (k p)), ← sum_three S (fun p => UQ p (k p))] at c
  unfold loQ hiQ
  rcases c with c | c
  · left
    have h := (Rat.cast_le (K := ℝ)).2 c
    push_cast at h ⊢
    exact h
  · right
    have h := (Rat.cast_lt (K := ℝ)).2 c
    push_cast at h ⊢
    exact h

/-- Termwise enclosure of a real score. -/
def Enclosed (k : Counts) (t : Port → ℝ) : Prop :=
  ∀ p, ((LQ p (k p) : ℚ) : ℝ) ≤ t p ∧ t p ≤ ((UQ p (k p) : ℚ) : ℝ)

theorem loQ_nonneg (k : Counts) (S : Finset Port) : (0 : ℝ) ≤ ((loQ k S : ℚ) : ℝ) := by
  unfold loQ
  push_cast
  exact Finset.sum_nonneg fun p _ => by
    unfold LQ; push_cast
    exact le_min (mul_nonneg (by exact_mod_cast gLo_nonneg p)
      (pow_nonneg (by norm_num [ELo]) _)) (by exact_mod_cast capLo_nonneg)

theorem lift_fire {k : Counts} {S : Finset Port} {t : Port → ℝ} (ht : Enclosed k t)
    (c : (903 / 1000 : ℝ) ≤ ((loQ k S : ℚ) : ℝ) * (11 / 20)) :
    903 / 1000 ≤ (∑ p ∈ S, t p) * response 1 := by
  have lo : ((loQ k S : ℚ) : ℝ) ≤ ∑ p ∈ S, t p := by
    unfold loQ; push_cast; exact Finset.sum_le_sum fun p _ => (ht p).1
  have R1 := response_one_lower
  have := loQ_nonneg k S
  nlinarith

theorem lift_silent {k : Counts} {S : Finset Port} {t : Port → ℝ} (ht : Enclosed k t)
    (c : ((hiQ k S : ℚ) : ℝ) * (56 / 100) < 8969 / 10000) :
    (∑ p ∈ S, t p) * response 1 < 8969 / 10000 := by
  have lo : ((loQ k S : ℚ) : ℝ) ≤ ∑ p ∈ S, t p := by
    unfold loQ; push_cast; exact Finset.sum_le_sum fun p _ => (ht p).1
  have hi : ∑ p ∈ S, t p ≤ ((hiQ k S : ℚ) : ℝ) := by
    unfold hiQ; push_cast; exact Finset.sum_le_sum fun p _ => (ht p).2
  have R2 := response_one_upper
  have R0 := response_one_pos
  have t0 : 0 ≤ ∑ p ∈ S, t p := (loQ_nonneg k S).trans lo
  nlinarith

/-! ## 4. `T2BoxMargin` -/

/-- The nominal grid terms are enclosed. -/
theorem nominal_term_bounds (p : Port) (j : ℕ) :
    ((LQ p j : ℚ) : ℝ) ≤ Real.exp (nominalGrid.z p j) ∧
      Real.exp (nominalGrid.z p j) ≤ ((UQ p j : ℚ) : ℝ) := by
  have g : InRelativeBox (3 / 1000) (nominalGain p) (Real.exp (Real.log (nominalGain p))) := by
    rw [Real.exp_log (nominalGain_pos p)]
    have := nominalGain_pos p
    constructor <;> nlinarith
  have c : InRelativeBox (3 / 1000) 4 (Real.exp (Real.log 4)) := by
    rw [Real.exp_log (by norm_num)]; constructor <;> norm_num
  exact term_bounds (gLo_nonneg p) (gain_bounds g)
    (exp_d_bounds (by norm_num [nominalGrid]) (by norm_num [nominalGrid])) (cap_bounds c) j

/-- **T2, proved.** Every device of the ±0.3 % box, with birth gains within
±0.3 % of nominal, has certified cap counts `(5, 3, 5)` and certifies the
nominal fire predicate. -/
theorem t2BoxMargin : T2BoxMargin := by
  intro θ level z0 box config lv thr gains
  have dB : ∀ p, 597 / 1000 ≤ dose θ p ∧ dose θ p ≤ 603 / 1000 := by
    intro p
    obtain ⟨⟨e1, e2⟩, ⟨a1, a2⟩⟩ := thr p
    unfold dose
    constructor <;> linarith
  have devTerm : ∀ p j, ((LQ p j : ℚ) : ℝ) ≤ Real.exp ((gridOf θ z0 nominalK).z p j) ∧
      Real.exp ((gridOf θ z0 nominalK).z p j) ≤ ((UQ p j : ℚ) : ℝ) := by
    intro p j
    have c : InRelativeBox (3 / 1000) 4 (Real.exp (Real.log ((θ 0).cap p))) := by
      rw [Real.exp_log (box.cap_positive 0 p)]; exact (box.2 0 p).1
    exact term_bounds (gLo_nonneg p) (gain_bounds (gains p))
      (exp_d_bounds (dB p).1 (dB p).2) (cap_bounds c) j
  refine ⟨fun p => ?_, ?_⟩
  · -- certified cap counts
    have hc := (cap_bounds (box.2 0 p).1).2
    have hg := (gain_bounds (gains p)).1
    have hd := (exp_d_bounds (dB p).1 (dB p).2).1
    rw [← Real.exp_le_exp, Real.exp_log (box.cap_positive 0 p), Real.exp_add,
      Real.exp_nat_mul]
    have E0 : (0 : ℝ) ≤ ((ELo : ℚ) : ℝ) := by simp [ELo]; norm_num
    have pw := pow_le_pow_left₀ E0 hd (nominalK p)
    have g0 : (0 : ℝ) ≤ ((gLo p : ℚ) : ℝ) := by exact_mod_cast gLo_nonneg p
    have key : ((capHi : ℚ) : ℝ) ≤ ((gLo p : ℚ) : ℝ) * ((ELo : ℚ) : ℝ) ^ nominalK p := by
      fin_cases p <;> simp [capHi, gLo, ELo, nominalK] <;> norm_num
    calc (θ 0).cap p ≤ _ := hc
      _ ≤ _ := key
      _ ≤ _ := mul_le_mul hg pw (pow_nonneg E0 _) (Real.exp_pos _).le
  · -- the nominal fire predicate is certified
    intro k hk S
    have hk' : ∀ p, k p ≤ nominalK p := hk
    have R0 := response_one_pos
    have thrIff : thrOf 1 ≤ nominalGrid.score k S ↔
        9 / 10 ≤ nominalGrid.score k S * response 1 := by
      unfold thrOf; rw [div_le_iff₀ R0]; norm_num
    have nomE : Enclosed k (fun p => Real.exp (nominalGrid.z p (k p))) :=
      fun p => nominal_term_bounds p (k p)
    have devE : Enclosed k (fun p => Real.exp ((gridOf θ z0 nominalK).z p (k p))) :=
      fun p => devTerm p (k p)
    obtain ⟨l1, l2⟩ := lv
    simp only [nominalFire, Grid.scoreFire]
    rcases case_rat k hk' S with c | c
    · have n := lift_fire (S := S) nomE c
      have d := lift_fire (S := S) devE c
      change 903 / 1000 ≤ nominalGrid.score k S * response 1 at n
      change 903 / 1000 ≤ (gridOf θ z0 nominalK).score k S * response 1 at d
      have f : thrOf 1 ≤ nominalGrid.score k S := thrIff.2 (by linarith)
      refine ⟨fun _ => by linarith, fun hf => ?_⟩
      simp [f] at hf
    · have n := lift_silent (S := S) nomE c
      have d := lift_silent (S := S) devE c
      change nominalGrid.score k S * response 1 < 8969 / 10000 at n
      change (gridOf θ z0 nominalK).score k S * response 1 < 8969 / 10000 at d
      have f : ¬ thrOf 1 ≤ nominalGrid.score k S := fun h => by linarith [thrIff.1 h]
      refine ⟨fun hf => ?_, fun _ => by linarith⟩
      simp [f] at hf

/-! ## 5. The nominal results, unconditional -/

/-- **Every device of the ±0.3 % box realises the same discrete system
`nominalSys`.** A spaced schedule delivered to any such device, from the grid
origin, ends at rest with the gains of `nominalSys.sys.run` of the lesson list,
after `nominalSys.firesAlong` FIREs, with `b` unchanged. -/
theorem box_realises_nominal {θ : Fin 1 → Parameters} {level : ℝ}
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
      Corr (gridOf θ z0 nominalK) u (nominalSys.sys.run (sched.map Prod.snd)) :=
  box_realises_nominal_of_t2 t2BoxMargin box config lv thr gains state recovery origin sp time pend

/-- **The dichotomy for the nominal native system, unconditional.** (A) Without
competition, every admissible order ends at `nominalSys.formula C`. (B)
`nominalSys` is OWF-complete. -/
theorem nominal_dichotomy (C : Multiset (Finset Port)) :
    (LessonSys.NoCompetition C → ∀ h, General.System.Admissible C h →
      nominalSys.sys.run h = nominalSys.formula C) ∧
    Universal.OWFComplete nominalSys.sys := by
  refine ⟨(nominal_dichotomy_of_t2 C).1, ?_⟩
  -- a witness device: the nominal fabrication point itself is not needed; any
  -- device of the box certifies `nominalFire`, so use `owfComplete_of_silent_port`
  -- with the nominal certificate at port 0.
  refine LessonSys.owfComplete_of_silent_port (D := nominalSys) (p := 0) (by decide) ?_
  -- port 0 alone at birth: enclosure `UQ 0 0 = 0.3009`, robustly silent
  have hk : ∀ p, (fun _ => 0 : Counts) p ≤ nominalK p := fun _ => Nat.zero_le _
  have c := case_rat (fun _ => 0) hk {0}
  have nomE : Enclosed (fun _ => 0) (fun p => Real.exp (nominalGrid.z p 0)) :=
    fun p => nominal_term_bounds p 0
  rcases c with c | c
  · exfalso
    have : ((loQ (fun _ => 0) {0} : ℚ) : ℝ) = 3 / 10 * (997 / 1000) := by
      simp [loQ, LQ, gLo, ELo, capLo]; norm_num
    rw [this] at c; norm_num at c
  · have n := lift_silent (S := {0}) nomE c
    change nominalGrid.score (fun _ => 0) {0} * response 1 < 8969 / 10000 at n
    have R0 := response_one_pos
    have f : ¬ thrOf 1 ≤ nominalGrid.score (fun _ => 0) {0} := by
      unfold thrOf; rw [div_le_iff₀ R0]; intro h; linarith
    change decide (thrOf 1 ≤ nominalGrid.score (fun _ => 0) {0}) = false
    simp [f]

end RecursiveLearning.Native.Lesson
