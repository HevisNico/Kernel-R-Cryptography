import M4.SkewCarried

/-! # M5c: the carried skewed FIRE step with a sharp FIRE lower bound

`skewedFireStepCarriedT` is `skewedFireStepCarried` with M4's crude lower latency bound
(`batchDrive · h(lo)` as if every delivery had arrived with the earliest one, and late pulses
measured from `min a + lo`) replaced by a **date** `T` below which the superposed drive provably
stays under the FIRE level:
`1/10 + 10⁻⁴ + Σ_p g_p · R(T - a_p) < level` (every `T - a_p ≤ 1`). Late pulses are then
measured from `T` (`a_p ≤ T + Λ`), which is within the box uncertainty of the true FIRE date.
The proof is M4's, with the first-hit argument run against `T`. -/

namespace RecursiveLearning.Native.M4.Skew
open KernelR.Hybrid Set MeasureTheory RecursiveLearning.Native RecursiveLearning.Native.Batch

/-- `R` is monotone up to the end of the pulse. -/
theorem R_mono_le_one {u v : ℝ} (huv : u ≤ v) (hv : v ≤ 1) : R u ≤ R v := by
  rcases le_or_gt u 0 with hu | hu
  · rw [R_nonpos hu]; exact R_nonneg v
  · rw [R_pulse hu.le (huv.trans hv), R_pulse (hu.le.trans huv) hv]
    exact response_strictMono_pulse.monotoneOn ⟨hu.le, huv.trans hv⟩ ⟨hu.le.trans huv, hv⟩ huv

set_option maxHeartbeats 1000000 in
/-- **The skewed FIRE step at a carried recovery** (any `b ∈ [7/100, 11/10]`). -/
theorem skewedFireStepCarriedT {θ : Fin 1 → Parameters} {level rest hi Λ Bm : ℝ}
    {s : Snapshot 1} {S : Finset Port} {a : Port → ℝ} {p0 : Port}
    (box : @PhysicalBox 1 θ (3 / 1000)) (config : BatchConfig θ level)
    (lv : InRelativeBox (3 / 1000) 1 level)
    (thrB : ∀ p, InRelativeBox (3 / 1000) (2 / 25) ((θ 0).thresholds.error p) ∧
      InRelativeBox (3 / 1000) (1 / 200) ((θ 0).thresholds.auxReady p))
    (state : RestState θ s) (recovery : 7 / 100 ≤ s.x 0 .b)
    (hBm : min (11 / 10) (s.x 0 .b + ((S.card : ℝ) - 1) / 10) ≤ Bm)
    (hΛ : (Λ + 529 / 1000) * Bm < 9162 / 10000)
    (queue : s.pending = arrivalQueue S a) (hp0 : p0 ∈ S)
    (arr : ∀ p ∈ S, s.time ≤ a p ∧ a p + 24 ≤ rest)
    (T : ℝ) (lead : ∃ p ∈ S, a p + 1 / 20 ≤ T) (hT1 : ∀ p ∈ S, T - a p ≤ 1)
    (h0 : 0 ≤ hi) (h1 : hi ≤ 1)
    (belowT : 1 / 10 + 1 / 10000 + ∑ p ∈ S, Real.exp (s.x 0 (.z p)) * R (T - a p) < level)
    (above : level ≤ 1 / 10 + ∑ p ∈ S, Real.exp (s.x 0 (.z p)) * R (a p0 + hi - a p))
    (H1 : ∀ p ∈ S, a p0 + hi < a p + 6 / 5)
    (H2 : ∀ p ∈ S, a p ≤ T + Λ) :
    ∃ u tf count, Reach θ s u [tf] count ∧ RestState θ u ∧ u.time = rest ∧ u.pending = [] ∧
      (∀ q, u.x 0 (.z q) = s.x 0 (.z q)) ∧ T < tf ∧ tf ≤ a p0 + hi ∧
      s.x 0 .b ≤ u.x 0 .b ∧ u.x 0 .b ≤ min (11 / 10) (s.x 0 .b + ((S.card : ℝ) - 1) / 10) ∧
      ((∀ p ∈ S, a p + 1 / 20 ≤ tf) → u.x 0 .b = s.x 0 .b) ∧
      u.x 0 .b ≤ s.x 0 .b + ((S.filter (fun p => T < a p + 1 / 20)).card : ℝ) / 10 := by
  have recovery' : 7 / 100 ≤ s.x 0 .b ∧ s.x 0 .b ≤ 11 / 10 := ⟨recovery, state.recovery.2⟩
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
    have c : 0 ≤ (s.x 0 .q - 1 / 10) * Real.exp (-(1 / 2) * (a p0 + hi - s.time)) :=
      mul_nonneg (by linarith [q0b.1]) (Real.exp_pos _).le
    show level ≤ 1 / 10 + (s.x 0 .q - 1 / 10) * Real.exp (-(1 / 2) * (a p0 + hi - s.time)) +
      ∑ p ∈ S, Real.exp (s.x 0 (.z p)) * R (a p0 + hi - a p)
    linarith
  obtain ⟨tf, tf1, tf2, tf3, tf4⟩ := first_hit (qPre_continuous L0)
    (show s.time ≤ a p0 + hi by linarith [(arr p0 hp0).1])
    (by rw [show s.time = L0.T0 from rfl, qPre_T0 L0 (fun p hp => (arr p hp).1)]
        show s.x 0 .q < level; linarith) preAbove
  have tfT : T < tf := by
    by_contra h
    push Not at h
    have e1 : Real.exp (-(1 / 2) * (tf - s.time)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [tf1])
    have c : (s.x 0 .q - 1 / 10) * Real.exp (-(1 / 2) * (tf - s.time)) ≤ 1 / 10000 := by
      have := mul_le_mul_of_nonneg_left e1 (show 0 ≤ s.x 0 .q - 1 / 10 by linarith [q0b.1])
      linarith [q0b.2]
    have sum : ∑ p ∈ S, Real.exp (s.x 0 (.z p)) * R (tf - a p) ≤
        ∑ p ∈ S, Real.exp (s.x 0 (.z p)) * R (T - a p) :=
      Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
        (R_mono_le_one (by linarith) (hT1 p hp)) (Real.exp_pos _).le
    have : qPre L0 tf < level := by
      show 1 / 10 + (s.x 0 .q - 1 / 10) * Real.exp (-(1 / 2) * (tf - s.time)) +
        ∑ p ∈ S, Real.exp (s.x 0 (.z p)) * R (tf - a p) < level
      linarith
    linarith [tf3]
  have tfLo : a pm + 1 / 20 < tf := by
    obtain ⟨p, hp, hpT⟩ := lead
    linarith [hmin p hp]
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
  have bLo := fun t => bF_ge (L := L1) box (by show s.x 0 .b ≤ 11 / 10; linarith [recovery'.2]) t
  have bHi : ∀ t, bF θ L1 t ≤ Bm := fun t => by
    have u1 := bU_le_card (L := L1) box hpm silZero t
    have : bF θ L1 t ≤ min (11 / 10) (s.x 0 .b + ((S.card : ℝ) - 1) / 10) :=
      min_le_min le_rfl (by simpa using u1)
    exact this.trans hBm
  have Bpos : 0 < Bm := lt_of_lt_of_le (lt_min (by norm_num) (by
    have : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.2 ⟨p0, hp0⟩
    linarith)) hBm
  have b0e : L1.b0 = s.x 0 .b := rfl
  have qEnd : qSlow θ L1 (tE L1 + 14) ≤ 1 / 10 := by
    unfold qSlow
    have I : 98 / 100 ≤ ∫ v in tE L1..tE L1 + 14, bF θ L1 v := by
      have := intervalIntegral.integral_mono_on (show tE L1 ≤ tE L1 + 14 by linarith)
        (intervalIntegrable_const (μ := volume) (c := (7 / 100 : ℝ))) ((bF_continuous θ L1).intervalIntegrable _ _)
        (fun t _ => by linarith [bLo t, recovery'.1])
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
  have slowLen : (tR - tE L) * Bm ≥ 9162 / 10000 := by
    have I : (∫ v in tE L..tR, bF θ L v) ≤ ∫ v in tE L..tR, Bm :=
      intervalIntegral.integral_mono_on tR1.le ((bF_continuous θ L).intervalIntegrable _ _)
        intervalIntegrable_const (fun t _ => bHi t)
    rw [intervalIntegral.integral_const, smul_eq_mul, Iint] at I
    have l : (9162 / 10000 : ℝ) ≤ Real.log (5 / 2) := by
      rw [show (5 / 2 : ℝ) = 2 * (5 / 4) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    linarith
  have slowLen' : Λ + 529 / 1000 < tR - tE L := by
    by_contra h; push Not at h
    have := mul_le_mul_of_nonneg_right h Bpos.le
    linarith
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
      have := H2 p hp
      show sil θ L1 p + _ + _ < tR; unfold sil
      have := (dM p).2
      have := dS_tight box p (thrB p).1
      have := dE_tight box p (thrB p).1 (thrB p).2
      have := dF_tight lv
      rw [tEeq] at slowLen'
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
        rw [add_zero, min_eq_right (by linarith [recovery'.2])]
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
  have bEnd : v.x 0 .b = bF θ L rest := by rw [on.recov, date]
  refine ⟨v, tf, e.moveCount, ⟨e, by rw [emissionTimes_single, he]; rfl, rfl⟩, ?_, date, ?_,
    fun q => on.gains q, tfT, tf2, ?_, ?_, ?_, ?_⟩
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
  · rw [bEnd]; exact bF_ge (L := L) box recovery'.2 rest
  · rw [bEnd]
    have u1 : bU θ L rest ≤ L.b0 + ((L.S.card : ℝ) - 1) / 10 := bU_le_card (L := L) box hpm silZero rest
    exact min_le_min le_rfl u1
  · intro early
    rw [bEnd]
    have z : bU θ L rest = s.x 0 .b := by
      show L.b0 + _ = _
      rw [Finset.sum_eq_zero fun p hp => contrib_zero (L := L) (by
        have := silM p hp; have := early p hp
        show sil θ L1 p ≤ tf; norm_num at *; linarith) rest]
      simp [L, L1, L0]
    unfold bF; rw [z, min_eq_right recovery'.2]
  · rw [bEnd]
    refine (bF_le_bU θ L rest).trans ?_
    show s.x 0 .b + ∑ p ∈ S, (1 / 2) * (mk θ L p (mlo L p) - mk θ L p (clp θ L p rest)) ≤ _
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p => T < a p + 1 / 20)]
    have h1 : ∑ p ∈ S.filter (fun p => ¬ T < a p + 1 / 20),
        (1 / 2) * (mk θ L p (mlo L p) - mk θ L p (clp θ L p rest)) = 0 :=
      Finset.sum_eq_zero fun p hp => by
        obtain ⟨hpS, hpT⟩ := Finset.mem_filter.1 hp
        push Not at hpT
        exact contrib_zero (L := L) (by
          have := silM p hpS
          show sil θ L1 p ≤ tf; norm_num at *; linarith) rest
    have h2 := Finset.sum_le_sum (s := S.filter (fun p => T < a p + 1 / 20)) fun p _ =>
      (contrib_bounds (L := L) (box.rates_positive 0 p).1 rest).2
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    rw [h1]; linarith

/-- Each protected MARK section raises the uncapped recovery by at most `1/10`. -/
theorem bU_le_all {θ : Fin 1 → Parameters} {L : Tl} {ε : ℝ} (box : @PhysicalBox 1 θ ε) (t : ℝ) :
    bU θ L t ≤ L.b0 + (L.S.card : ℝ) / 10 := by
  unfold bU
  have s1 := Finset.sum_le_sum (s := L.S) fun p _ =>
    (contrib_bounds (L := L) (box.rates_positive 0 p).1 t).2
  rw [Finset.sum_const, nsmul_eq_mul] at s1
  linarith

set_option maxHeartbeats 1000000 in
/-- **The sharp skewed step without a leading pulse** (`skewedFireStepCarriedT` without the
hypothesis that some pulse arrives `1/20` before `T`): the recovery bound loses one protected
MARK section (`|S|/10` instead of `(|S|-1)/10`). -/
theorem skewedFireStepCarriedW {θ : Fin 1 → Parameters} {level rest hi Λ Bm : ℝ}
    {s : Snapshot 1} {S : Finset Port} {a : Port → ℝ} {p0 : Port}
    (box : @PhysicalBox 1 θ (3 / 1000)) (config : BatchConfig θ level)
    (lv : InRelativeBox (3 / 1000) 1 level)
    (thrB : ∀ p, InRelativeBox (3 / 1000) (2 / 25) ((θ 0).thresholds.error p) ∧
      InRelativeBox (3 / 1000) (1 / 200) ((θ 0).thresholds.auxReady p))
    (state : RestState θ s) (recovery : 7 / 100 ≤ s.x 0 .b)
    (hBm : min (11 / 10) (s.x 0 .b + (S.card : ℝ) / 10) ≤ Bm)
    (hΛ : (Λ + 529 / 1000) * Bm < 9162 / 10000)
    (queue : s.pending = arrivalQueue S a) (hp0 : p0 ∈ S)
    (arr : ∀ p ∈ S, s.time ≤ a p ∧ a p + 24 ≤ rest)
    (T : ℝ) (hT1 : ∀ p ∈ S, T - a p ≤ 1)
    (h0 : 0 ≤ hi) (h1 : hi ≤ 1)
    (belowT : 1 / 10 + 1 / 10000 + ∑ p ∈ S, Real.exp (s.x 0 (.z p)) * R (T - a p) < level)
    (above : level ≤ 1 / 10 + ∑ p ∈ S, Real.exp (s.x 0 (.z p)) * R (a p0 + hi - a p))
    (H1 : ∀ p ∈ S, a p0 + hi < a p + 6 / 5)
    (H2 : ∀ p ∈ S, a p ≤ T + Λ) :
    ∃ u tf count, Reach θ s u [tf] count ∧ RestState θ u ∧ u.time = rest ∧ u.pending = [] ∧
      (∀ q, u.x 0 (.z q) = s.x 0 (.z q)) ∧ T < tf ∧ tf ≤ a p0 + hi ∧
      s.x 0 .b ≤ u.x 0 .b ∧ u.x 0 .b ≤ min (11 / 10) (s.x 0 .b + (S.card : ℝ) / 10) ∧
      ((∀ p ∈ S, a p + 1 / 20 ≤ tf) → u.x 0 .b = s.x 0 .b) ∧
      u.x 0 .b ≤ s.x 0 .b + ((S.filter (fun p => T < a p + 1 / 20)).card : ℝ) / 10 := by
  have recovery' : 7 / 100 ≤ s.x 0 .b ∧ s.x 0 .b ≤ 11 / 10 := ⟨recovery, state.recovery.2⟩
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
    have c : 0 ≤ (s.x 0 .q - 1 / 10) * Real.exp (-(1 / 2) * (a p0 + hi - s.time)) :=
      mul_nonneg (by linarith [q0b.1]) (Real.exp_pos _).le
    show level ≤ 1 / 10 + (s.x 0 .q - 1 / 10) * Real.exp (-(1 / 2) * (a p0 + hi - s.time)) +
      ∑ p ∈ S, Real.exp (s.x 0 (.z p)) * R (a p0 + hi - a p)
    linarith
  obtain ⟨tf, tf1, tf2, tf3, tf4⟩ := first_hit (qPre_continuous L0)
    (show s.time ≤ a p0 + hi by linarith [(arr p0 hp0).1])
    (by rw [show s.time = L0.T0 from rfl, qPre_T0 L0 (fun p hp => (arr p hp).1)]
        show s.x 0 .q < level; linarith) preAbove
  have tfT : T < tf := by
    by_contra h
    push Not at h
    have e1 : Real.exp (-(1 / 2) * (tf - s.time)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [tf1])
    have c : (s.x 0 .q - 1 / 10) * Real.exp (-(1 / 2) * (tf - s.time)) ≤ 1 / 10000 := by
      have := mul_le_mul_of_nonneg_left e1 (show 0 ≤ s.x 0 .q - 1 / 10 by linarith [q0b.1])
      linarith [q0b.2]
    have sum : ∑ p ∈ S, Real.exp (s.x 0 (.z p)) * R (tf - a p) ≤
        ∑ p ∈ S, Real.exp (s.x 0 (.z p)) * R (T - a p) :=
      Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
        (R_mono_le_one (by linarith) (hT1 p hp)) (Real.exp_pos _).le
    have : qPre L0 tf < level := by
      show 1 / 10 + (s.x 0 .q - 1 / 10) * Real.exp (-(1 / 2) * (tf - s.time)) +
        ∑ p ∈ S, Real.exp (s.x 0 (.z p)) * R (tf - a p) < level
      linarith
    linarith [tf3]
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
  -- the reopening date
  have bLo := fun t => bF_ge (L := L1) box (by show s.x 0 .b ≤ 11 / 10; linarith [recovery'.2]) t
  have bHi : ∀ t, bF θ L1 t ≤ Bm := fun t => by
    have u1 := bU_le_all (L := L1) box t
    have : bF θ L1 t ≤ min (11 / 10) (s.x 0 .b + (S.card : ℝ) / 10) :=
      min_le_min le_rfl (by simpa using u1)
    exact this.trans hBm
  have Bpos : 0 < Bm := lt_of_lt_of_le (lt_min (by norm_num) (by
    have : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.2 ⟨p0, hp0⟩
    linarith)) hBm
  have b0e : L1.b0 = s.x 0 .b := rfl
  have qEnd : qSlow θ L1 (tE L1 + 14) ≤ 1 / 10 := by
    unfold qSlow
    have I : 98 / 100 ≤ ∫ v in tE L1..tE L1 + 14, bF θ L1 v := by
      have := intervalIntegral.integral_mono_on (show tE L1 ≤ tE L1 + 14 by linarith)
        (intervalIntegrable_const (μ := volume) (c := (7 / 100 : ℝ))) ((bF_continuous θ L1).intervalIntegrable _ _)
        (fun t _ => by linarith [bLo t, recovery'.1])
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
  have slowLen : (tR - tE L) * Bm ≥ 9162 / 10000 := by
    have I : (∫ v in tE L..tR, bF θ L v) ≤ ∫ v in tE L..tR, Bm :=
      intervalIntegral.integral_mono_on tR1.le ((bF_continuous θ L).intervalIntegrable _ _)
        intervalIntegrable_const (fun t _ => bHi t)
    rw [intervalIntegral.integral_const, smul_eq_mul, Iint] at I
    have l : (9162 / 10000 : ℝ) ≤ Real.log (5 / 2) := by
      rw [show (5 / 2 : ℝ) = 2 * (5 / 4) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    linarith
  have slowLen' : Λ + 529 / 1000 < tR - tE L := by
    by_contra h; push Not at h
    have := mul_le_mul_of_nonneg_right h Bpos.le
    linarith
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
      have := H2 p hp
      show sil θ L1 p + _ + _ < tR; unfold sil
      have := (dM p).2
      have := dS_tight box p (thrB p).1
      have := dE_tight box p (thrB p).1 (thrB p).2
      have := dF_tight lv
      rw [tEeq] at slowLen'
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
        rw [add_zero, min_eq_right (by linarith [recovery'.2])]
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
  have bEnd : v.x 0 .b = bF θ L rest := by rw [on.recov, date]
  refine ⟨v, tf, e.moveCount, ⟨e, by rw [emissionTimes_single, he]; rfl, rfl⟩, ?_, date, ?_,
    fun q => on.gains q, tfT, tf2, ?_, ?_, ?_, ?_⟩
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
  · rw [bEnd]; exact bF_ge (L := L) box recovery'.2 rest
  · rw [bEnd]
    have u1 : bU θ L rest ≤ L.b0 + (L.S.card : ℝ) / 10 := bU_le_all (L := L) box rest
    exact min_le_min le_rfl u1
  · intro early
    rw [bEnd]
    have z : bU θ L rest = s.x 0 .b := by
      show L.b0 + _ = _
      rw [Finset.sum_eq_zero fun p hp => contrib_zero (L := L) (by
        have := silM p hp; have := early p hp
        show sil θ L1 p ≤ tf; norm_num at *; linarith) rest]
      simp [L, L1, L0]
    unfold bF; rw [z, min_eq_right recovery'.2]
  · rw [bEnd]
    refine (bF_le_bU θ L rest).trans ?_
    show s.x 0 .b + ∑ p ∈ S, (1 / 2) * (mk θ L p (mlo L p) - mk θ L p (clp θ L p rest)) ≤ _
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p => T < a p + 1 / 20)]
    have h1 : ∑ p ∈ S.filter (fun p => ¬ T < a p + 1 / 20),
        (1 / 2) * (mk θ L p (mlo L p) - mk θ L p (clp θ L p rest)) = 0 :=
      Finset.sum_eq_zero fun p hp => by
        obtain ⟨hpS, hpT⟩ := Finset.mem_filter.1 hp
        push Not at hpT
        exact contrib_zero (L := L) (by
          have := silM p hpS
          show sil θ L1 p ≤ tf; norm_num at *; linarith) rest
    have h2 := Finset.sum_le_sum (s := S.filter (fun p => T < a p + 1 / 20)) fun p _ =>
      (contrib_bounds (L := L) (box.rates_positive 0 p).1 rest).2
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    rw [h1]; linarith

end RecursiveLearning.Native.M4.Skew
