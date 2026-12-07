import M4.SkewFlow

/-! # M4, skewed FIRE: the timeline of one cell

The intended trajectory of a cell that receives one pulse per port of `S` on its own date and
fires once. Every port of `S` goes through six events (arrival, MARK, SILENT, end of the pulse,
ERROR, READY); the main cell through three (FIRE, end of FAST, reopening). Between events every
coordinate is an explicit function of the date: `sensorTl`, `mainTl`, and the recovery rate
`bF`, which a sensor raises only during a MARK section after the FIRE (protected MARK). -/

namespace RecursiveLearning.Native.M4.Skew
open KernelR.Hybrid Set MeasureTheory RecursiveLearning.Native

/-- The data of a timeline. -/
structure Tl where
  T0 : ℝ
  S : Finset Port
  A : Port → ℝ
  M : Port → ℝ
  tf : ℝ
  tR : ℝ
  level : ℝ
  q0 : ℝ
  b0 : ℝ
  m0 : Port → ℝ
  z0 : Port → ℝ

variable (θ : Fin 1 → Parameters) (L : Tl)

noncomputable def Tl.gain (p : Port) : ℝ := Real.exp (L.z0 p)
noncomputable def sil (p : Port) : ℝ := L.M p + decayTime 1 (4 / 5) ((θ 0).lm p)
noncomputable def errD (p : Port) : ℝ :=
  sil θ L p + decayTime (4 / 5) ((θ 0).thresholds.error p) ((θ 0).ls p)
noncomputable def rdy (p : Port) : ℝ :=
  errD θ L p + decayTime ((θ 0).thresholds.error p) ((θ 0).thresholds.auxReady p) ((θ 0).le p)
noncomputable def tE : ℝ := L.tf + decayTime L.level (1 / 4) a

/-- The six event dates of a port. -/
noncomputable def ev (p : Port) : ℕ → ℝ
  | 0 => L.A p
  | 1 => L.M p
  | 2 => sil θ L p
  | 3 => L.A p + 1
  | 4 => errD θ L p
  | _ => rdy θ L p

/-- The three event dates of the main cell. -/
noncomputable def evM : ℕ → ℝ
  | 0 => L.tf
  | 1 => tE L
  | _ => L.tR

noncomputable def mA (p : Port) : ℝ := relax (1 / 2) (1 / 40) (L.m0 p) L.T0 (L.A p)

/-- The charge of the sensor of `p` in phase `k`. -/
noncomputable def sensorTl (p : Port) : ℕ → ℝ → ℝ
  | 0, t => relax (1 / 2) (1 / 40) (L.m0 p) L.T0 t
  | 1, t => auxPulse (mA L p) ((θ 0).inputGain p) (L.A p) t
  | 2, t => Real.exp (-(θ 0).lm p * (t - L.M p))
  | 3, t => 4 / 5 * Real.exp (-(θ 0).ls p * (t - sil θ L p))
  | 4, t => 4 / 5 * Real.exp (-(θ 0).ls p * (t - sil θ L p))
  | 5, t => (θ 0).thresholds.error p * Real.exp (-(θ 0).le p * (t - errD θ L p))
  | _, t => relax (1 / 2) (1 / 40) ((θ 0).thresholds.auxReady p) (rdy θ L p) t

def auxOf : ℕ → AuxMode
  | 2 => .mark
  | 3 => .silent
  | 4 => .silent
  | 5 => .error
  | _ => .ready

def rawOf (p : Port) : ℕ → Option ℝ
  | 1 => some (L.A p)
  | 2 => some (L.A p)
  | 3 => some (L.A p)
  | _ => none

/-- The response of the main charge to one pulse, `u` units after it arrives. -/
noncomputable def R (u : ℝ) : ℝ := response (max 0 (min u 1)) * Real.exp (-(1 / 2) * (max u 1 - 1))

/-- The main charge before the FIRE. -/
noncomputable def qPre (t : ℝ) : ℝ :=
  1 / 10 + (L.q0 - 1 / 10) * Real.exp (-(1 / 2) * (t - L.T0)) + ∑ p ∈ L.S, L.gain p * R (t - L.A p)

noncomputable def mlo (p : Port) : ℝ := max (L.M p) L.tf
noncomputable def mhi (p : Port) : ℝ := max (mlo L p) (sil θ L p)
noncomputable def clp (p : Port) (t : ℝ) : ℝ := max (mlo L p) (min t (mhi θ L p))
noncomputable def mk (p : Port) (t : ℝ) : ℝ := Real.exp (-(θ 0).lm p * (t - L.M p))

/-- The recovery rate without its cap: raised by the protected MARK sections. -/
noncomputable def bU (t : ℝ) : ℝ :=
  L.b0 + ∑ p ∈ L.S, (1 / 2) * (mk θ L p (mlo L p) - mk θ L p (clp θ L p t))

/-- The recovery rate: `bU`, projected onto the cap `11/10` (CELL.md: `1[b < 1.1]`). -/
noncomputable def bF (t : ℝ) : ℝ := min (11 / 10) (bU θ L t)

noncomputable def qSlow (t : ℝ) : ℝ := 1 / 4 * Real.exp (-∫ v in tE L..t, bF θ L v)

def mainOf : ℕ → MainMode
  | 1 => .fast
  | 2 => .slow
  | _ => .ready

noncomputable def mainTl : ℕ → ℝ → ℝ
  | 0, t => qPre L t
  | 1, t => L.level * Real.exp (-a * (t - L.tf))
  | 2, t => qSlow θ L t
  | _, _ => 1 / 10

/-- A state on the timeline, with port phases `k` and main phase `j`. -/
structure On (rest : ℝ) (k : Port → ℕ) (j : ℕ) (u : Snapshot 1) : Prop where
  time : L.T0 ≤ u.time ∧ u.time ≤ rest
  kS : ∀ p, p ∉ L.S → k p = 0
  kle : ∀ p, k p ≤ 6
  jle : j ≤ 3
  kLo : ∀ p ∈ L.S, 0 < k p → ev θ L p (k p - 1) ≤ u.time
  kHi : ∀ p ∈ L.S, k p < 6 → u.time ≤ ev θ L p (k p)
  jLo : 0 < j → evM L (j - 1) ≤ u.time
  jHi : j < 3 → u.time ≤ evM L j
  aux : ∀ p, u.aux 0 p = auxOf (k p)
  raw : ∀ p, u.raw 0 p = rawOf L p (k p)
  sensor : ∀ p, u.x 0 (.m p) = sensorTl θ L p (k p) u.time
  main : u.main 0 = mainOf j
  charge : u.x 0 .q = mainTl θ L j u.time
  recov : u.x 0 .b = bF θ L u.time
  gains : ∀ p, u.x 0 (.z p) = L.z0 p
  nodup : u.pending.Nodup
  pend : ∀ d, d ∈ u.pending ↔ ∃ p ∈ L.S, k p = 0 ∧ d = ⟨0, p, L.A p⟩
  phys : ParameterPhysicalInvariant θ u

/-! ## Basic facts -/

theorem R_continuous : Continuous R := by
  unfold R
  have : Continuous response := by unfold response; fun_prop
  fun_prop

theorem R_nonpos {u : ℝ} (h : u ≤ 0) : R u = 0 := by
  have h1 : max 0 (min u 1) = 0 := by
    rw [max_eq_left]; exact (min_le_left _ _).trans h
  have h2 : max u 1 = 1 := max_eq_right (by linarith)
  simp [R, h1, h2, response]

theorem R_pulse {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : R u = response u := by
  have e1 : max 0 (min u 1) = u := by rw [min_eq_left h1, max_eq_right h0]
  have e2 : max u 1 = 1 := max_eq_right h1
  simp [R, e1, e2]

theorem R_after {u : ℝ} (h : 1 ≤ u) : R u = response 1 * Real.exp (-(1 / 2) * (u - 1)) := by
  have e1 : max 0 (min u 1) = 1 := by rw [min_eq_right h]; norm_num
  have e2 : max u 1 = u := max_eq_left h
  simp [R, e1, e2]

theorem R_nonneg (u : ℝ) : 0 ≤ R u :=
  mul_nonneg (response_nonnegative (le_max_left _ _)) (Real.exp_pos _).le

/-- The response restarts at a later date. -/
theorem response_restart (o t τ : ℝ) :
    response (τ - o) = response (t - o) * Real.exp (-(1 / 2) * (τ - t)) +
      Real.exp (-a * (t - o)) * response (τ - t) := by
  have h := readyPulse_restart (1 / 10) 1 o t τ
  simp only [readyPulse] at h
  linarith

theorem R_restart_before {o t τ : ℝ} (ht : t ≤ τ) (hτ : τ ≤ o) :
    R (τ - o) = R (t - o) * Real.exp (-(1 / 2) * (τ - t)) := by
  rw [R_nonpos (by linarith), R_nonpos (by linarith)]; ring

theorem R_restart_live {o t τ : ℝ} (ho : o ≤ t) (ht : t ≤ τ) (hτ : τ ≤ o + 1) :
    R (τ - o) = R (t - o) * Real.exp (-(1 / 2) * (τ - t)) +
      Real.exp (-a * (t - o)) * response (τ - t) := by
  rw [R_pulse (by linarith) (by linarith), R_pulse (by linarith) (by linarith)]
  exact response_restart o t τ

theorem R_restart_after {o t τ : ℝ} (ho : o + 1 ≤ t) (ht : t ≤ τ) :
    R (τ - o) = R (t - o) * Real.exp (-(1 / 2) * (τ - t)) := by
  rw [R_after (by linarith), R_after (by linarith), mul_assoc, ← Real.exp_add]
  congr 2; ring

theorem bU_continuous : Continuous (bU θ L) := by
  unfold bU clp mk
  fun_prop

theorem bF_continuous : Continuous (bF θ L) := continuous_const.min (bU_continuous θ L)

theorem bF_le_cap (t : ℝ) : bF θ L t ≤ 11 / 10 := min_le_left _ _

theorem bF_le_bU (t : ℝ) : bF θ L t ≤ bU θ L t := min_le_right _ _

theorem bF_of_le {t : ℝ} (h : bU θ L t ≤ 11 / 10) : bF θ L t = bU θ L t := min_eq_right h

/-- The uncapped recovery only rises. -/
theorem bU_mono (hlm : ∀ p, 0 ≤ (θ 0).lm p) : Monotone (bU θ L) := by
  intro t t' h
  unfold bU
  have : ∀ p ∈ L.S, (1 / 2) * (mk θ L p (mlo L p) - mk θ L p (clp θ L p t)) ≤
      (1 / 2) * (mk θ L p (mlo L p) - mk θ L p (clp θ L p t')) := by
    intro p _
    have c : clp θ L p t ≤ clp θ L p t' := by
      unfold clp; exact max_le_max le_rfl (min_le_min h le_rfl)
    have e : mk θ L p (clp θ L p t') ≤ mk θ L p (clp θ L p t) := by
      unfold mk; apply Real.exp_le_exp.2; nlinarith [hlm p]
    linarith
  linarith [Finset.sum_le_sum this]

theorem clp_low {p : Port} {t : ℝ} (h : t ≤ mlo L p) : clp θ L p t = mlo L p := by
  unfold clp
  exact max_eq_left ((min_le_left _ _).trans h)

theorem clp_high {p : Port} {t : ℝ} (h : mhi θ L p ≤ t) : clp θ L p t = mhi θ L p := by
  unfold clp
  rw [min_eq_right h]
  exact max_eq_right (le_max_left _ _)

theorem clp_id {p : Port} {t : ℝ} (h0 : mlo L p ≤ t) (h1 : t ≤ sil θ L p) : clp θ L p t = t := by
  unfold clp mhi
  rw [max_eq_right (h0.trans h1), min_eq_left h1, max_eq_right h0]

end RecursiveLearning.Native.M4.Skew
