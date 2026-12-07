import M4.SkewRun

/-! # M4, skewed FIRE: the theorem

`skewedFireStep` proves the named obligation `SkewedFireStep` of `M4/Cell.lean`. From the
hypotheses of the obligation it builds a timeline (`Tl`): the MARK date of every pulse (first
contact of its sensor with the MARK level), the FIRE date `tf` (first contact of the summed
response with the FIRE level) and the reopening date `tR` (first contact of the SLOW charge, at
the moving recovery rate, with the reopen level). It checks the ordering facts `Sch` from the
constants of the ±0.3 % box (the margins behind `6/5` and `12/5`), and runs the cell along the
timeline (`run`). -/

namespace RecursiveLearning.Native.M4.Skew
open KernelR.Hybrid Set MeasureTheory RecursiveLearning.Native RecursiveLearning.Native.Batch

/-! ## Constants -/

theorem log2_lo : (6931471803 / 10000000000 : ℝ) ≤ Real.log 2 := by
  have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
theorem log2_hi : Real.log 2 ≤ 6931471808 / 10000000000 := by
  have := Real.log_two_lt_d9; norm_num at this ⊢; linarith

theorem log54_lo : (2231 / 10000 : ℝ) ≤ Real.log (5 / 4) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  exact exp_le_of (x := 2231 / 10000) (by norm_num [abs_of_nonneg])
    (by norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_nonneg])

theorem log54_hi : Real.log (5 / 4) ≤ 22315 / 100000 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  exact le_exp_of (x := 22315 / 100000) (by norm_num [abs_of_nonneg])
    (by norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_nonneg])

theorem log87_hi : Real.log (8 / 7) ≤ 1336 / 10000 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  exact le_exp_of (x := 1336 / 10000) (by norm_num [abs_of_nonneg])
    (by norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_nonneg])

theorem log10_eq : Real.log 10 = 3 * Real.log 2 + Real.log (5 / 4) := by
  rw [show (10 : ℝ) = 2 ^ 3 * (5 / 4) by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow]; norm_num

theorem log8_eq : Real.log 8 = 3 * Real.log 2 := by
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num

theorem a_eq : a = 2 * Real.log 2 := by
  unfold a; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num

/-! ## Durations in the box -/

section
variable {θ : Fin 1 → Parameters} (box : @PhysicalBox 1 θ (3 / 1000)) (p : Port)
include box

theorem lm_box : 997 / 1000 * (50 * Real.log (5 / 4)) ≤ (θ 0).lm p ∧
    (θ 0).lm p ≤ 1003 / 1000 * (50 * Real.log (5 / 4)) := by
  have h := (box.2 0 p).2.1
  unfold InRelativeBox at h
  constructor <;> nlinarith [h.1, h.2]

theorem ls_box : 997 / 1000 * (50 / 53 * (3 * Real.log 2)) ≤ (θ 0).ls p ∧
    (θ 0).ls p ≤ 1003 / 1000 * (50 / 53 * (3 * Real.log 2)) := by
  have h := (box.2 0 p).2.2.1
  unfold InRelativeBox at h
  rw [log8_eq] at h
  constructor <;> nlinarith [h.1, h.2]

theorem le_box : 997 / 1000 * (20 / 3 * a) ≤ (θ 0).le p := by
  have h := (box.2 0 p).2.2.2.1
  unfold InRelativeBox at h
  nlinarith [h.1]

theorem dM_bounds : 1 / (50 * (1003 / 1000)) ≤ decayTime 1 (4 / 5) ((θ 0).lm p) ∧
    decayTime 1 (4 / 5) ((θ 0).lm p) ≤ 1 / (50 * (997 / 1000)) := by
  obtain ⟨l1, l2⟩ := lm_box box p
  have L0 : 0 < Real.log (5 / 4) := by linarith [log54_lo]
  have lpos : 0 < (θ 0).lm p := by nlinarith
  unfold decayTime
  rw [show (1 : ℝ) / (4 / 5) = 5 / 4 by norm_num]
  constructor
  · rw [le_div_iff₀ lpos, div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]; nlinarith
  · rw [div_le_iff₀ lpos, div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]; nlinarith

theorem dS_bounds {err : ℝ} (e : 7 / 100 ≤ err ∧ err ≤ 2 / 25) :
    117 / 100 ≤ decayTime (4 / 5) err ((θ 0).ls p) ∧
    decayTime (4 / 5) err ((θ 0).ls p) ≤ 12456 / 10000 := by
  obtain ⟨l1, l2⟩ := ls_box box p
  have g1 := log2_lo; have g2 := log2_hi; have f1 := log54_lo; have f2 := log54_hi
  have f3 := log87_hi
  have lpos : 0 < (θ 0).ls p := by nlinarith
  have ep : 0 < err := by linarith
  unfold decayTime
  constructor
  · have lg : Real.log 10 ≤ Real.log (4 / 5 / err) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ ep]; linarith)
    rw [log10_eq] at lg
    rw [le_div_iff₀ lpos]; nlinarith
  · have lg : Real.log (4 / 5 / err) ≤ Real.log (80 / 7) :=
      Real.log_le_log (div_pos (by norm_num) ep) (by rw [div_le_iff₀ ep]; linarith)
    have e2 : Real.log (80 / 7) = Real.log 10 + Real.log (8 / 7) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [e2, log10_eq] at lg
    rw [div_le_iff₀ lpos]; nlinarith

theorem dE_bound {err aux : ℝ} (e : err ≤ 2 / 25) (x : 1 / 200 ≤ aux) (xe : aux < err) :
    decayTime err aux ((θ 0).le p) ≤ 301 / 1000 := by
  have l1 := le_box box p
  have g1 := log2_lo
  have ha : a = 2 * Real.log 2 := a_eq
  have lpos : 0 < (θ 0).le p := by nlinarith
  have xp : 0 < aux := by linarith
  have lg : Real.log (err / aux) ≤ Real.log 16 :=
    Real.log_le_log (div_pos (by linarith) xp) (by rw [div_le_iff₀ xp]; linarith)
  rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at lg
  unfold decayTime
  rw [div_le_iff₀ lpos]; push_cast at lg; nlinarith

end

theorem dF_bounds {level : ℝ} (h : 19 / 20 ≤ level ∧ level ≤ 21 / 20) :
    962 / 1000 ≤ decayTime level (1 / 4) a ∧ decayTime level (1 / 4) a ≤ 21 / 20 := by
  have a1 := a_lo; have a2 := a_hi
  have apos : 0 < a := by linarith
  unfold decayTime
  have e : Real.log (level / (1 / 4)) = a + Real.log level := by
    rw [show level / (1 / 4) = 4 * level by ring, Real.log_mul (by norm_num) (by linarith)]; rfl
  rw [e]
  constructor
  · have := Real.one_sub_inv_le_log_of_pos (show 0 < level by linarith)
    have : 1 - level⁻¹ ≥ 1 - 20 / 19 := by
      have : level⁻¹ ≤ 20 / 19 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      linarith
    rw [le_div_iff₀ apos]; nlinarith
  · have := Real.log_le_sub_one_of_pos (show 0 < level by linarith)
    rw [div_le_iff₀ apos]; nlinarith

/-! ## The MARK date of a pulse -/

theorem auxPulse_eq (i g o t : ℝ) :
    auxPulse i g o t = 1 / 40 + (i - 1 / 40) * Real.exp (-(1 / 2) * (t - o)) + g * response (t - o) := by
  unfold auxPulse readyPulse; ring

theorem r50_lo : (26957 / 1000000 : ℝ) ≤ response (1 / 50) := by
  have h := response_lower_bound (1 / 50)
  have e := Real.add_one_le_exp (-a * (1 / 50))
  have a1 := a_lo; have a2 := a_hi
  nlinarith

theorem mark_hit {θ : Fin 1 → Parameters} (box : @PhysicalBox 1 θ (3 / 1000)) (p : Port)
    {i o : ℝ} (band : RestBand i) :
    ∃ M, o + 1 / 60 < M ∧ M ≤ o + 1 / 40 ∧
      (∀ t ∈ Ico o M, auxPulse i ((θ 0).inputGain p) o t < 1) ∧
      auxPulse i ((θ 0).inputGain p) o M = 1 := by
  set g := (θ 0).inputGain p
  have a1 := a_lo; have a2 := a_hi
  have r50 := r50_lo
  have r50pos : 0 < response (1 / 50) := by linarith
  have hb := (box.2 0 p).2.2.2.2
  unfold InRelativeBox at hb
  have nom : (1 - 1 / 40) / response (1 / 50) * response (1 / 50) = 39 / 40 := by
    rw [div_mul_cancel₀ _ r50pos.ne']; norm_num
  have gr1 : 997 / 1000 * (39 / 40) ≤ g * response (1 / 50) := by
    have := mul_le_mul_of_nonneg_right hb.1 r50pos.le
    nlinarith
  have gr2 : g * response (1 / 50) ≤ 1003 / 1000 * (39 / 40) := by
    have := mul_le_mul_of_nonneg_right hb.2 r50pos.le
    nlinarith
  have g0 : 0 ≤ g := by nlinarith
  have gmax : g ≤ 3628 / 100 := by nlinarith
  have r50up : response (1 / 50) ≤ a * (1 / 50) := response_upper (by norm_num)
  obtain ⟨b1, b2⟩ := band
  have early (t : ℝ) (h0 : o ≤ t) (h1 : t ≤ o + 1 / 60) : auxPulse i g o t < 1 := by
    rw [auxPulse_eq]
    have r := response_upper (show 0 ≤ t - o by linarith)
    have r0 := response_nonnegative (show 0 ≤ t - o by linarith)
    have e1 : Real.exp (-(1 / 2) * (t - o)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have e0 := Real.exp_pos (-(1 / 2) * (t - o))
    have c : (i - 1 / 40) * Real.exp (-(1 / 2) * (t - o)) ≤ 1 / 100000 := by
      rcases le_or_gt (i - 1 / 40) 0 with h | h
      · nlinarith
      · nlinarith
    have : g * response (t - o) ≤ 3628 / 100 * (1386295 / 1000000 * (1 / 60)) := by
      have := mul_le_mul gmax r r0 (by norm_num)
      nlinarith
    linarith
  have late : 1 ≤ auxPulse i g o (o + 1 / 40) := by
    rw [auxPulse_eq, show o + 1 / 40 - o = 1 / 40 by ring]
    have r := response_lower_bound (1 / 40)
    have e := Real.add_one_le_exp (-a * (1 / 40))
    have r40 : 12 / 10 * response (1 / 50) ≤ response (1 / 40) := by nlinarith
    have e1 : Real.exp (-(1 / 2) * (1 / 40 : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    have e0 := Real.exp_pos (-(1 / 2) * (1 / 40 : ℝ))
    have c : -(1 / 100000) ≤ (i - 1 / 40) * Real.exp (-(1 / 2) * (1 / 40)) := by
      rcases le_or_gt (i - 1 / 40) 0 with h | h
      · nlinarith
      · nlinarith
    have := mul_le_mul_of_nonneg_left r40 g0
    nlinarith
  have cont : Continuous (auxPulse i g o) := by
    unfold auxPulse readyPulse response; fun_prop
  obtain ⟨M, m1, m2, m3, m4⟩ := first_hit cont (show o ≤ o + 1 / 40 by norm_num)
    (by rw [auxPulse_initial]; linarith) late
  refine ⟨M, ?_, m2, m4, m3⟩
  by_contra h
  push Not at h
  linarith [early M m1.le h]

/-! ## The main charge before the FIRE -/

section
variable (L : Tl)

theorem qPre_continuous : Continuous (qPre L) := by
  unfold qPre
  refine Continuous.add (by fun_prop) (continuous_finsetSum _ fun p _ => ?_)
  exact continuous_const.mul (R_continuous.comp (continuous_id.sub continuous_const))

theorem qPre_T0 (hA : ∀ p ∈ L.S, L.T0 ≤ L.A p) : qPre L L.T0 = L.q0 := by
  unfold qPre
  rw [Finset.sum_eq_zero fun p hp => by rw [R_nonpos (by linarith [hA p hp]), mul_zero]]
  simp

theorem qPre_le (hq : L.q0 - 1 / 10 ≤ 1 / 10000) (hq' : 1 / 10 ≤ L.q0) {t lo : ℝ} (ht : L.T0 ≤ t)
    (l0 : 0 ≤ lo) (l1 : lo ≤ 1) (hlo : ∀ p ∈ L.S, t - L.A p ≤ lo) :
    qPre L t ≤ 1 / 10 + 1 / 10000 + (∑ p ∈ L.S, L.gain p) * response lo := by
  unfold qPre
  have e1 : Real.exp (-(1 / 2) * (t - L.T0)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have c : (L.q0 - 1 / 10) * Real.exp (-(1 / 2) * (t - L.T0)) ≤ 1 / 10000 := by
    have := mul_le_mul_of_nonneg_left e1 (show 0 ≤ L.q0 - 1 / 10 by linarith); linarith
  have sum : ∑ p ∈ L.S, L.gain p * R (t - L.A p) ≤ ∑ p ∈ L.S, L.gain p * response lo := by
    apply Finset.sum_le_sum
    intro p hp
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rcases le_or_gt (t - L.A p) 0 with h | h
    · rw [R_nonpos h]; exact response_nonnegative l0
    · rw [R_pulse h.le ((hlo p hp).trans l1)]
      exact response_strictMono_pulse.monotoneOn ⟨h.le, (hlo p hp).trans l1⟩ ⟨l0, l1⟩ (hlo p hp)
  rw [Finset.sum_mul]
  linarith

theorem qPre_ge (hq' : 1 / 10 ≤ L.q0) {p0 : Port} (hp0 : p0 ∈ L.S) {hi : ℝ} (h0 : 0 ≤ hi)
    (h1 : hi ≤ 1) : 1 / 10 + L.gain p0 * response hi ≤ qPre L (L.A p0 + hi) := by
  unfold qPre
  have c : 0 ≤ (L.q0 - 1 / 10) * Real.exp (-(1 / 2) * (L.A p0 + hi - L.T0)) :=
    mul_nonneg (by linarith) (Real.exp_pos _).le
  have one : L.gain p0 * R (L.A p0 + hi - L.A p0) ≤ ∑ p ∈ L.S, L.gain p * R (L.A p0 + hi - L.A p) :=
    Finset.single_le_sum (f := fun p => L.gain p * R (L.A p0 + hi - L.A p))
      (fun p _ => mul_nonneg (Real.exp_pos _).le (R_nonneg _)) hp0
  rw [show L.A p0 + hi - L.A p0 = hi by ring, R_pulse h0 h1] at one
  linarith

end

/-! ## The recovery rate -/

section
variable {θ : Fin 1 → Parameters} {L : Tl}

theorem mk_anti (hl : 0 < (θ 0).lm p) {x y : ℝ} (h : x ≤ y) : mk θ L p y ≤ mk θ L p x := by
  unfold mk; exact Real.exp_le_exp.2 (by nlinarith)

theorem mk_sil (hl : 0 < (θ 0).lm p) : mk θ L p (sil θ L p) = 4 / 5 := by
  unfold mk sil
  have := decay_at (x := 1) (thr := 4 / 5) (rate := (θ 0).lm p) one_pos (by norm_num) hl
  rw [one_mul] at this
  rw [show L.M p + decayTime 1 (4 / 5) ((θ 0).lm p) - L.M p = decayTime 1 (4 / 5) ((θ 0).lm p) by ring]
  exact this

theorem contrib_bounds (hl : 0 < (θ 0).lm p) (t : ℝ) :
    0 ≤ (1 / 2) * (mk θ L p (mlo L p) - mk θ L p (clp θ L p t)) ∧
    (1 / 2) * (mk θ L p (mlo L p) - mk θ L p (clp θ L p t)) ≤ 1 / 10 := by
  have c1 : mlo L p ≤ clp θ L p t := le_max_left _ _
  constructor
  · have := mk_anti (L := L) hl c1; linarith
  · rcases le_or_gt (sil θ L p) (mlo L p) with h | h
    · have e : mhi θ L p = mlo L p := max_eq_left h
      have : clp θ L p t = mlo L p := by unfold clp; rw [e]; exact max_eq_left (min_le_right _ _)
      rw [this]; norm_num
    · have e : mhi θ L p = sil θ L p := max_eq_right h.le
      have c2 : clp θ L p t ≤ sil θ L p := by
        unfold clp; rw [e]; exact max_le h.le (min_le_right _ _)
      have m1 := mk_anti (L := L) hl c2
      rw [mk_sil hl] at m1
      have m2 : mk θ L p (mlo L p) ≤ 1 := by
        have hm : L.M p ≤ mlo L p := le_max_left _ _
        unfold mk; exact Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hl.le (sub_nonneg.2 hm)])
      linarith

theorem contrib_zero (h : sil θ L p ≤ L.tf) (t : ℝ) :
    (1 / 2) * (mk θ L p (mlo L p) - mk θ L p (clp θ L p t)) = 0 := by
  have h' : sil θ L p ≤ mlo L p := h.trans (le_max_right _ _)
  have e : mhi θ L p = mlo L p := max_eq_left h'
  have : clp θ L p t = mlo L p := by unfold clp; rw [e]; exact max_eq_left (min_le_right _ _)
  rw [this]; ring

theorem bU_ge (box : @PhysicalBox 1 θ ε) (t : ℝ) : L.b0 ≤ bU θ L t := by
  unfold bU
  have := Finset.sum_nonneg (s := L.S) fun p _ =>
    (contrib_bounds (L := L) (box.rates_positive 0 p).1 t).1
  linarith

theorem bF_ge (box : @PhysicalBox 1 θ ε) (hb : L.b0 ≤ 11 / 10) (t : ℝ) : L.b0 ≤ bF θ L t :=
  le_min hb (bU_ge box t)

/-- Each protected MARK section raises the uncapped recovery by at most `1/10`; the earliest
pulse's own MARK section is never protected (`hz`). -/
theorem bU_le_card (box : @PhysicalBox 1 θ ε) {pm : Port} (hpm : pm ∈ L.S) (hz : sil θ L pm ≤ L.tf)
    (t : ℝ) : bU θ L t ≤ L.b0 + ((L.S.card : ℝ) - 1) / 10 := by
  unfold bU
  rw [← Finset.add_sum_erase _ _ hpm, contrib_zero hz]
  have s1 := Finset.sum_le_sum (s := L.S.erase pm) fun p _ =>
    (contrib_bounds (L := L) (box.rates_positive 0 p).1 t).2
  rw [Finset.sum_const, nsmul_eq_mul] at s1
  have card : ((L.S.erase pm).card : ℝ) = (L.S.card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hpm, Nat.cast_sub (Finset.card_pos.2 ⟨pm, hpm⟩)]; norm_num
  rw [card] at s1
  linarith

theorem bF_le (box : @PhysicalBox 1 θ ε) {pm : Port} (hpm : pm ∈ L.S) (hz : sil θ L pm ≤ L.tf)
    (t : ℝ) : bF θ L t ≤ L.b0 + 2 / 10 := by
  refine (bF_le_bU θ L t).trans ?_
  unfold bU
  rw [← Finset.add_sum_erase _ _ hpm, contrib_zero hz]
  have s1 := Finset.sum_le_sum (s := L.S.erase pm) fun p _ =>
    (contrib_bounds (L := L) (box.rates_positive 0 p).1 t).2
  rw [Finset.sum_const, nsmul_eq_mul] at s1
  have card : ((L.S.erase pm).card : ℝ) ≤ 2 := by
    have h1 := Finset.card_erase_of_mem hpm
    have h2 : L.S.card ≤ 3 := by simpa using Finset.card_le_univ L.S
    have : (L.S.erase pm).card ≤ 2 := by omega
    exact_mod_cast this
  nlinarith

theorem qSlow_continuous : Continuous (qSlow θ L) := by
  have h : ∀ t, HasDerivAt (fun t => ∫ v in tE L..t, bF θ L v) (bF θ L t) t := fun t =>
    ((bF_continuous θ L).integral_hasStrictDerivAt (tE L) t).hasDerivAt
  have c : Continuous (fun t => ∫ v in tE L..t, bF θ L v) :=
    continuous_iff_continuousAt.2 fun t => (h t).continuousAt
  unfold qSlow; fun_prop

theorem qSlow_tE : qSlow θ L (tE L) = 1 / 4 := by simp [qSlow]

end

theorem relax_band_far {aux start t : ℝ} (h0 : 1 / 200 ≤ aux) (h1 : aux ≤ 2 / 25)
    (ht : start + 19 ≤ t) : RestBand (relax (1 / 2) (1 / 40) aux start t) := by
  unfold RestBand relax
  have e1 : Real.exp (-(1 / 2) * (t - start)) ≤ Real.exp (-(19 / 2)) :=
    Real.exp_le_exp.2 (by linarith)
  have e2 := exp_neg_long_wait
  have e0 := Real.exp_pos (-(1 / 2) * (t - start))
  constructor
  · rcases le_or_gt aux (1 / 40) with h | h <;> nlinarith
  · rcases le_or_gt aux (1 / 40) with h | h <;> nlinarith

/-! ## The theorem -/

/-- **The skewed FIRE step** (`SkewedFireStep`, M4's single-cell obligation, now a theorem). -/
theorem skewedFireStep : SkewedFireStep := by
  intro θ level rest lo hi s S a p0 box config state recovery queue hp0 arr l0 l1 h0 h1 below
    above H1 H2
  have a1 := a_lo; have a2 := a_hi
  have g1 := log2_lo; have g2 := log2_hi; have f1 := log54_lo; have f2 := log54_hi
  have fireB := config.fire
  -- MARK dates
  have hM' : ∀ p, p ∈ S → ∃ M, a p + 1 / 60 < M ∧ M ≤ a p + 1 / 40 ∧
      (∀ t ∈ Ico (a p) M, auxPulse (relax (1 / 2) (1 / 40) (s.x 0 (.m p)) s.time (a p))
        ((θ 0).inputGain p) (a p) t < 1) ∧
      auxPulse (relax (1 / 2) (1 / 40) (s.x 0 (.m p)) s.time (a p)) ((θ 0).inputGain p) (a p) M = 1 :=
    fun p hp => mark_hit box p (relax_restBand (arr p hp).1 (state.sensors p))
  choose! M hM using hM'
  let L0 : Tl := Tl.mk s.time S a M 0 0 level (s.x 0 .q) (s.x 0 .b) (fun p => s.x 0 (.m p))
    (fun p => s.x 0 (.z p))
  have q0b := state.charge
  -- the FIRE date
  obtain ⟨pm, hpm, hmin⟩ := S.exists_min_image a ⟨p0, hp0⟩
  have gainEq : (∑ p ∈ L0.S, L0.gain p) = batchDrive s S := rfl
  have preAbove : level ≤ qPre L0 (a p0 + hi) := by
    have := qPre_ge L0 q0b.1 (p0 := p0) hp0 h0 h1
    exact above.trans this
  obtain ⟨tf, tf1, tf2, tf3, tf4⟩ := first_hit (qPre_continuous L0)
    (show s.time ≤ a p0 + hi by linarith [(arr p0 hp0).1])
    (by rw [show s.time = L0.T0 from rfl, qPre_T0 L0 (fun p hp => (arr p hp).1)]
        show s.x 0 .q < level; linarith) preAbove
  have tfLo : a pm + lo < tf := by
    by_contra h
    push Not at h
    have := qPre_le L0 (by show s.x 0 .q - 1 / 10 ≤ 1 / 10000; linarith) q0b.1 tf1.le
      (by linarith) l1 (fun p hp => by show tf - a p ≤ lo; linarith [hmin p hp])
    rw [gainEq] at this
    linarith
  let L1 : Tl := { L0 with tf := tf }
  -- durations
  have dM := fun p => dM_bounds box p
  have entry := config.entry
  have exit := config.exit
  have dS := fun p => dS_bounds box p (entry p)
  have dE := fun p => dE_bound box p (entry p).2 (exit p).1 (exit p).2
  have dF := dF_bounds fireB
  have silM : ∀ p ∈ S, sil θ L1 p ≤ a p + 1 / 40 + 1 / (50 * (997 / 1000)) := fun p hp => by
    unfold sil; linarith [(hM p hp).2.1, (dM p).2]
  have silZero : sil θ L1 pm ≤ L1.tf := by
    have := silM pm hpm; show sil θ L1 pm ≤ tf; norm_num at this ⊢; linarith
  -- the reopening date
  have bLo := fun t => bF_ge (L := L1) box (by show s.x 0 .b ≤ 11 / 10; linarith [recovery.2]) t
  have bHi := fun t => bF_le (L := L1) box hpm silZero t
  have b0e : L1.b0 = s.x 0 .b := rfl
  have qEnd : qSlow θ L1 (tE L1 + 14) ≤ 1 / 10 := by
    unfold qSlow
    have I : 98 / 100 ≤ ∫ v in tE L1..tE L1 + 14, bF θ L1 v := by
      have := intervalIntegral.integral_mono_on (show tE L1 ≤ tE L1 + 14 by linarith)
        (intervalIntegrable_const (μ := volume) (c := (7 / 100 : ℝ))) ((bF_continuous θ L1).intervalIntegrable _ _)
        (fun t _ => by linarith [bLo t, recovery.1])
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    have l : Real.log (5 / 2) ≤ 98 / 100 := by
      rw [show (5 / 2 : ℝ) = 2 * (5 / 4) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    have e : Real.exp (-∫ v in tE L1..tE L1 + 14, bF θ L1 v) ≤ 2 / 5 := by
      calc Real.exp (-∫ v in tE L1..tE L1 + 14, bF θ L1 v) ≤ Real.exp (-Real.log (5 / 2)) :=
            Real.exp_le_exp.2 (by linarith)
        _ = 2 / 5 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    linarith
  obtain ⟨tR, tR1, tR2, tR3, tR4⟩ := first_hit (f := fun t => -qSlow θ L1 t)
    (qSlow_continuous (L := L1)).neg (show tE L1 ≤ tE L1 + 14 by linarith)
    (show -qSlow θ L1 (tE L1) < -(1 / 10) by rw [qSlow_tE]; norm_num)
    (show -(1 / 10) ≤ -qSlow θ L1 (tE L1 + 14) by linarith)
  let L : Tl := { L1 with tR := tR }
  have Iint : (∫ v in tE L..tR, bF θ L v) = Real.log (5 / 2) := by
    have h3 : -qSlow θ L1 tR = -(1 / 10) := tR3
    have h : qSlow θ L1 tR = 1 / 10 := by linarith
    unfold qSlow at h
    have : Real.exp (-∫ v in tE L1..tR, bF θ L1 v) = Real.exp (Real.log (2 / 5)) := by
      rw [Real.exp_log (by norm_num)]; linarith
    have := Real.exp_injective this
    show (∫ v in tE L1..tR, bF θ L1 v) = _
    rw [show (5 / 2 : ℝ) = (2 / 5)⁻¹ by norm_num, Real.log_inv]; linarith
  have slowLen : 3054 / 1000 ≤ tR - tE L := by
    have I : (∫ v in tE L..tR, bF θ L v) ≤ ∫ v in tE L..tR, (3 / 10 : ℝ) :=
      intervalIntegral.integral_mono_on tR1.le ((bF_continuous θ L).intervalIntegrable _ _)
        intervalIntegrable_const (fun t _ => by
          have := bHi t; show bF θ L1 t ≤ 3 / 10; linarith [recovery.2])
    rw [intervalIntegral.integral_const, smul_eq_mul, Iint] at I
    have l : (9162 / 10000 : ℝ) ≤ Real.log (5 / 2) := by
      rw [show (5 / 2 : ℝ) = 2 * (5 / 4) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    nlinarith
  have tEeq : tE L = tf + decayTime level (1 / 4) KernelR.Hybrid.a := rfl
  -- the ordering facts
  have sch : Sch θ L rest := {
    cell := config.cell
    fireB := fireB
    thr := fun p => ⟨by linarith [(exit p).1], (exit p).2, by linarith [(entry p).2]⟩
    start := fun p hp => (arr p hp).1
    order := fun p hp => by
      have m := hM p hp
      refine ⟨by show a p < M p; linarith, ?_, ?_, ?_⟩
      · show M p < M p + _; have := (dM p).1; norm_num at this ⊢; linarith
      · have := silM p hp; show sil θ L1 p < a p + 1; norm_num at this; linarith
      · show a p + 1 < sil θ L1 p + _; unfold sil
        have := (dM p).1; have := (dS p).1; norm_num at *; linarith
    markBelow := fun p hp => (hM p hp).2.2.1
    markAt := fun p hp => (hM p hp).2.2.2
    m0 := fun p => by show s.x 0 (.m p) < 1; linarith [(state.sensors p).2]
    preT := tf1
    preBelow := tf4
    preAt := tf3
    slowT := tR1
    slowAbove := fun t ht => by
      have : -qSlow θ L1 t < -(1 / 10) := tR4 t ht
      show 1 / 10 < qSlow θ L1 t; linarith
    slowAt := by
      have : -qSlow θ L1 tR = -(1 / 10) := tR3
      show qSlow θ L1 tR = 1 / 10; linarith
    errAfter := fun p hp => by
      have m := hM p hp
      have := H1 p hp
      show tf < sil θ L1 p + _; unfold sil
      have := (dM p).1; have := (dS p).1; norm_num at *; linarith
    rdyBefore := fun p hp => by
      have m := hM p hp
      have := H2 p hp pm hpm
      show sil θ L1 p + _ + _ < tR; unfold sil
      have := (dM p).2; have := (dS p).2; have := dE p; have := dF.1
      rw [tEeq] at slowLen
      norm_num at *; linarith
    tRrest := by
      have := (arr p0 hp0).2
      have t2 : tR ≤ tf + decayTime level (1 / 4) KernelR.Hybrid.a + 14 := tR2
      show tR < rest
      linarith [dF.2]
    markShort := fun p => by have := (dM p).2; norm_num at this ⊢; linarith }
  -- the start
  have start : On θ L rest (fun _ => 0) 0 s := {
    time := ⟨le_rfl, by have := arr p0 hp0; show s.time ≤ rest; linarith⟩
    kS := fun _ _ => rfl
    kle := fun _ => by norm_num
    jle := by norm_num
    kLo := fun _ _ h => absurd h (lt_irrefl 0)
    kHi := fun p hp _ => (arr p hp).1
    jLo := fun h => absurd h (lt_irrefl 0)
    jHi := fun _ => tf1.le
    aux := fun p => state.aux p
    raw := fun p => state.raw p
    sensor := fun p => by
      show s.x 0 (.m p) = relax (1 / 2) (1 / 40) (s.x 0 (.m p)) s.time s.time
      rw [relax_initial]
    main := state.main
    charge := (qPre_T0 L (fun p hp => (arr p hp).1)).symm
    recov := by
      show s.x 0 .b = bF θ L s.time
      unfold bF bU
      rw [Finset.sum_eq_zero]
      · show s.x 0 .b = min (11 / 10) (s.x 0 .b + 0)
        rw [add_zero, min_eq_right (by linarith [recovery.2])]
      intro p hp
      have m := hM p hp
      have : s.time ≤ mlo L p :=
        (le_of_lt (by linarith [(arr p hp).1])).trans (le_max_left (M p) tf)
      rw [clp_low θ L this]; ring
    gains := fun _ => rfl
    nodup := by
      rw [queue]; unfold arrivalQueue
      exact List.Nodup.map (fun p q h => congrArg Delivery.port h) (Finset.nodup_toList S)
    pend := fun d => by
      rw [queue]; unfold arrivalQueue
      simp only [List.mem_map, Finset.mem_toList]
      constructor
      · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, by simp, rfl⟩
      · rintro ⟨p, hp, -, rfl⟩; exact ⟨p, hp, rfl⟩
    phys := state.physical }
  -- the run
  obtain ⟨v, k', j', em, on, date⟩ := run sch box _ start rfl
  simp only [↓reduceIte] at em
  have j3 : j' = 3 := by
    by_contra h
    have := on.jHi (by have := on.jle; omega)
    have e : evM L j' ≤ tR := by
      rcases (show j' = 0 ∨ j' = 1 ∨ j' = 2 by have := on.jle; omega) with e | e | e <;>
        subst e <;> simp only [evM]
      · exact (sch.tfE.trans sch.slowT).le
      · exact sch.slowT.le
      · exact le_rfl
    linarith [sch.tRrest]
  have k6 := post_final sch box on j3
  have rdyB : ∀ p ∈ S, rdy θ L p ≤ a p + 16 / 10 := fun p hp => by
    have m := hM p hp
    show sil θ L1 p + _ + _ ≤ _; unfold sil
    have := (dM p).2; have := (dS p).2; have := dE p
    norm_num at *; linarith
  obtain ⟨e, he⟩ := em
  refine ⟨v, tf, e.moveCount, ⟨e, by rw [emissionTimes_single, he]; rfl, rfl⟩, ?_, date, ?_,
    fun q => on.gains q, ⟨pm, hpm, tfLo⟩, tf2⟩
  · have phys := on.phys
    exact {
      main := by rw [on.main, j3]; rfl
      aux := fun q => by
        rw [on.aux q]
        by_cases hq : q ∈ S
        · rw [k6 q hq]; rfl
        · rw [on.kS q hq]; rfl
      raw := fun q => by
        rw [on.raw q]
        by_cases hq : q ∈ S
        · rw [k6 q hq]; rfl
        · rw [on.kS q hq]; rfl
      charge := by rw [on.charge, j3]; simp only [mainTl]; norm_num
      sensors := fun q => by
        rw [on.sensor q]
        by_cases hq : q ∈ S
        · rw [k6 q hq]
          simp only [sensorTl]
          have := rdyB q hq
          have := (arr q hq).2
          exact relax_band_far (exit q).1 (by linarith [(exit q).2, (entry q).2])
            (by rw [date]; linarith)
        · rw [on.kS q hq]
          exact relax_restBand (by rw [date]; exact on.time.1.trans (by rw [date])) (state.sensors q)
      recovery := phys.recovery 0
      energy := phys.reserve 0
      caps := phys.gain 0 }
  · apply List.eq_nil_iff_forall_not_mem.2
    intro d hd
    obtain ⟨p, hp, h0, -⟩ := (on.pend d).1 hd
    rw [k6 p hp] at h0
    exact absurd h0 (by norm_num)

end RecursiveLearning.Native.M4.Skew
