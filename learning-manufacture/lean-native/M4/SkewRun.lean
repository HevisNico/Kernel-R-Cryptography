import M4.SkewTimeline

/-! # M4, skewed FIRE: the run along the timeline

Under the ordering facts `Sch`, a state on the timeline runs to the horizon: at each date the due
events are taken one at a time (`jump_step`), and between them the cell follows the explicit
flow `genAt` (`flow_step`). The run emits the FIRE at `tf` and nothing else. -/

namespace RecursiveLearning.Native.M4.Skew
open KernelR.Hybrid Set MeasureTheory RecursiveLearning.Native

variable {θ : Fin 1 → Parameters} {L : Tl}

/-- The ordering facts of a timeline. -/
structure Sch (θ : Fin 1 → Parameters) (L : Tl) (rest : ℝ) : Prop where
  cell : CellConfig θ L.level
  fireB : 19 / 20 ≤ L.level ∧ L.level ≤ 21 / 20
  thr : ∀ p, 0 < (θ 0).thresholds.auxReady p ∧
    (θ 0).thresholds.auxReady p < (θ 0).thresholds.error p ∧ (θ 0).thresholds.error p < 4 / 5
  start : ∀ p ∈ L.S, L.T0 ≤ L.A p
  order : ∀ p ∈ L.S, L.A p < L.M p ∧ L.M p < sil θ L p ∧ sil θ L p < L.A p + 1 ∧
    L.A p + 1 < errD θ L p
  markBelow : ∀ p ∈ L.S, ∀ t ∈ Ico (L.A p) (L.M p), sensorTl θ L p 1 t < 1
  markAt : ∀ p ∈ L.S, sensorTl θ L p 1 (L.M p) = 1
  m0 : ∀ p, L.m0 p < 1
  preT : L.T0 < L.tf
  preBelow : ∀ t ∈ Ico L.T0 L.tf, qPre L t < L.level
  preAt : qPre L L.tf = L.level
  slowT : tE L < L.tR
  slowAbove : ∀ t ∈ Ico (tE L) L.tR, 1 / 10 < qSlow θ L t
  slowAt : qSlow θ L L.tR = 1 / 10
  errAfter : ∀ p ∈ L.S, L.tf < errD θ L p
  rdyBefore : ∀ p ∈ L.S, rdy θ L p < L.tR
  tRrest : L.tR < rest
  markShort : ∀ p, decayTime 1 (4 / 5) ((θ 0).lm p) ≤ 1 / 45

section
variable {rest : ℝ} {ε : ℝ}

theorem Sch.errRdy (sch : Sch θ L rest) (box : @PhysicalBox 1 θ ε) (p : Port) :
    errD θ L p < rdy θ L p := by
  unfold rdy
  have r := (box.rates_positive 0 p).2.2
  obtain ⟨h0, h1, -⟩ := sch.thr p
  have : 0 < decayTime ((θ 0).thresholds.error p) ((θ 0).thresholds.auxReady p) ((θ 0).le p) :=
    div_pos (Real.log_pos ((one_lt_div h0).2 h1)) r
  linarith

theorem Sch.tfE (sch : Sch θ L rest) : L.tf < tE L := by
  unfold tE
  have apos : 0 < a := by linarith [a_coarse_bounds.1]
  have : 0 < decayTime L.level (1 / 4) a :=
    div_pos (Real.log_pos ((one_lt_div (by norm_num)).2 (by linarith [sch.fireB.1]))) apos
  linarith

theorem Sch.ev_succ (sch : Sch θ L rest) (box : @PhysicalBox 1 θ ε) {p : Port} (hp : p ∈ L.S)
    (i : ℕ) : ev θ L p i ≤ ev θ L p (i + 1) := by
  obtain ⟨o1, o2, o3, o4⟩ := sch.order p hp
  have o5 := sch.errRdy box p
  match i with
  | 0 => exact o1.le
  | 1 => exact o2.le
  | 2 => exact o3.le
  | 3 => exact o4.le
  | 4 => exact o5.le
  | n + 5 => exact le_rfl

theorem Sch.ev_mono (sch : Sch θ L rest) (box : @PhysicalBox 1 θ ε) {p : Port} (hp : p ∈ L.S)
    {i i' : ℕ} (h : i ≤ i') : ev θ L p i ≤ ev θ L p i' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (sch.ev_succ box hp _)

theorem Sch.ev_le_rdy (sch : Sch θ L rest) (box : @PhysicalBox 1 θ ε) {p : Port} (hp : p ∈ L.S)
    (i : ℕ) : ev θ L p i ≤ rdy θ L p := by
  rcases le_or_gt i 5 with h | h
  · exact sch.ev_mono box hp h
  · match i, h with
    | n + 6, _ => exact le_rfl

end

/-! ## Consistency of the flow with the timeline -/

theorem k_cases {k : ℕ} (h : k ≤ 6) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega

theorem sensor_flow {rest : ℝ} {k : Port → ℕ} {j : ℕ} {u : Snapshot 1}
    (on : On θ L rest k j u) (p : Port) (τ : ℝ) :
    drivenSensor θ u p τ = sensorTl θ L p (k p) τ := by
  have hx := on.sensor p
  have ha := on.aux p
  have hr := on.raw p
  rcases k_cases (on.kle p) with h | h | h | h | h | h | h <;> rw [h] at hx ha hr <;> rw [h]
  · rw [drivenSensor_ready ha, rawScale_none hr, mul_zero, auxPulse_zero_eq_relax, hx]
    exact relax_relax _ _ _ _ _ _
  · have rs : rawScale u p = Real.exp (-a * (u.time - L.A p)) := by
      simp [rawScale, hr, rawInputScale, rawOf]
    rw [drivenSensor_ready ha, rs, hx]
    exact auxPulse_restart _ _ _ _ _
  · rw [drivenSensor_mark ha, hx]
    simp only [sensorTl]
    rw [← Real.exp_add]; congr 1; ring
  · rw [drivenSensor_silent ha, hx]
    simp only [sensorTl]
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  · rw [drivenSensor_silent ha, hx]
    simp only [sensorTl]
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  · have e : u.aux 0 p = .error := ha
    have d : drivenSensor θ u p τ =
        u.x 0 (.m p) * Real.exp (-(θ 0).le p * (τ - u.time)) := by
      simp [drivenSensor, sensorRate, protectedReadyRate, e]
    rw [d, hx]
    simp only [sensorTl]
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  · rw [drivenSensor_ready ha, rawScale_none hr, mul_zero, auxPulse_zero_eq_relax, hx]
    exact relax_relax _ _ _ _ _ _

/-- A date before the next event of every component. -/
structure Ahead (θ : Fin 1 → Parameters) (L : Tl) (k : Port → ℕ) (j : ℕ) (u : Snapshot 1)
    (τ : ℝ) : Prop where
  le : u.time ≤ τ
  port : ∀ p ∈ L.S, k p < 6 → τ ≤ ev θ L p (k p)
  main : j < 3 → τ ≤ evM L j
  /-- The flow does not cross the date at which the uncapped recovery reaches the cap. -/
  clamp : bU θ L u.time < 11 / 10 → (∀ v ∈ Ico u.time τ, bU θ L v < 11 / 10) ∧ bU θ L τ ≤ 11 / 10

section
variable {rest ε : ℝ} {k : Port → ℕ} {j : ℕ} {u : Snapshot 1} {τ : ℝ}

theorem pre_term (sch : Sch θ L rest) (box : @PhysicalBox 1 θ ε) (on : On θ L rest k j u)
    (ah : Ahead θ L k j u τ) {p : Port} (hp : p ∈ L.S) :
    R (τ - L.A p) = R (u.time - L.A p) * Real.exp (-(1 / 2) * (τ - u.time)) +
      rawInputScale (rawOf L p (k p)) u.time * response (τ - u.time) := by
  have lo := on.kLo p hp
  have hi := ah.port p hp
  have mono := fun {i i'} (h : i ≤ i') => sch.ev_mono box hp (i := i) (i' := i') h
  rcases k_cases (on.kle p) with h | h | h | h | h | h | h <;> rw [h] at lo hi <;>
    simp only [h, rawOf, rawInputScale]
  · rw [R_restart_before ah.le (by simpa [ev] using hi (by norm_num))]; ring
  · exact R_restart_live (by simpa [ev] using lo (by norm_num)) ah.le
      ((hi (by norm_num)).trans (mono (show 1 ≤ 3 by norm_num)))
  · exact R_restart_live ((mono (show 0 ≤ 1 by norm_num)).trans (lo (by norm_num))) ah.le
      ((hi (by norm_num)).trans (mono (show 2 ≤ 3 by norm_num)))
  · exact R_restart_live ((mono (show 0 ≤ 2 by norm_num)).trans (lo (by norm_num))) ah.le
      (hi (by norm_num))
  · rw [R_restart_after (by simpa [ev] using lo (by norm_num)) ah.le]; ring
  · rw [R_restart_after ((mono (show 3 ≤ 4 by norm_num)).trans (lo (by norm_num))) ah.le]; ring
  · rw [R_restart_after ((mono (show 3 ≤ 5 by norm_num)).trans (lo (by norm_num))) ah.le]; ring

theorem amp_eq (on : On θ L rest k j u) :
    drivenAmplitude u = ∑ p ∈ L.S, L.gain p * rawInputScale (rawOf L p (k p)) u.time := by
  unfold drivenAmplitude
  rw [← Finset.sum_subset (Finset.subset_univ L.S)]
  · apply Finset.sum_congr rfl
    intro p _
    simp [rawScale, on.raw p, on.gains p, Tl.gain]
  · intro p _ hp
    simp [rawScale, on.raw p, on.kS p hp, rawOf, rawInputScale]

theorem charge_pre (sch : Sch θ L rest) (box : @PhysicalBox 1 θ ε) (on : On θ L rest k j u)
    (ah : Ahead θ L k j u τ) (hj : j = 0) : genCharge θ u τ = qPre L τ := by
  have hm : u.main 0 = .ready := by rw [on.main, hj]; rfl
  have hq : u.x 0 .q = qPre L u.time := by rw [on.charge, hj]; rfl
  simp only [genCharge, hm]
  rw [amp_eq on, hq]
  unfold readyPulse qPre
  have split : Real.exp (-(1 / 2) * (τ - L.T0)) =
      Real.exp (-(1 / 2) * (u.time - L.T0)) * Real.exp (-(1 / 2) * (τ - u.time)) := by
    rw [← Real.exp_add]; congr 1; ring
  have sums : ∑ p ∈ L.S, L.gain p * R (τ - L.A p) =
      (∑ p ∈ L.S, L.gain p * R (u.time - L.A p)) * Real.exp (-(1 / 2) * (τ - u.time)) +
      (∑ p ∈ L.S, L.gain p * rawInputScale (rawOf L p (k p)) u.time) * response (τ - u.time) := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    rw [pre_term sch box on ah hp]; ring
  rw [split, sums]
  ring

theorem Prot_iff (on : On θ L rest k j u) (p : Port) :
    Prot u p ↔ k p = 2 ∧ (j = 1 ∨ j = 2) := by
  unfold Prot
  rw [on.aux p, on.main]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rcases k_cases (on.kle p) with h | h | h | h | h | h | h <;> rw [h] at h1 <;>
        first | exact h | exact absurd h1 (by decide)
    · rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by have := on.jle; omega) with h | h | h | h <;>
        rw [h] at h2 <;> first | exact absurd rfl h2 | simp [h]
  · rintro ⟨h1, h2⟩
    rw [h1]
    rcases h2 with h | h <;> rw [h] <;> exact ⟨rfl, by decide⟩

theorem tf_le (sch : Sch θ L rest) (on : On θ L rest k j u) (hj : 0 < j) : L.tf ≤ u.time := by
  have l := on.jLo hj
  have l3 := sch.tfE
  have l4 := sch.slowT
  rcases (show j = 1 ∨ j = 2 ∨ j = 3 by have := on.jle; omega) with h | h | h <;>
    subst h <;> simp [evM] at l <;> linarith

theorem recU (on : On θ L rest k j u) (hb : u.x 0 .b < 11 / 10) : u.x 0 .b = bU θ L u.time := by
  have r := on.recov
  unfold bF at r
  rcases le_total (bU θ L u.time) (11 / 10) with h | h
  · rw [min_eq_right h] at r; exact r
  · rw [min_eq_left h] at r; linarith

theorem rec_flowU (sch : Sch θ L rest) (box : @PhysicalBox 1 θ ε) (on : On θ L rest k j u)
    (ah : Ahead θ L k j u τ) (hrec : u.x 0 .b = bU θ L u.time) {v : ℝ} (hv : u.time ≤ v ∧ v ≤ τ) :
    u.x 0 .b + ∑ q : Port, (if Prot u q then (1 / 2) * (u.x 0 (.m q) - drivenSensor θ u q v)
      else 0) = bU θ L v := by
  rw [hrec]
  unfold bU
  rw [← Finset.sum_subset (Finset.subset_univ L.S) (f := fun q =>
    if Prot u q then (1 / 2) * (u.x 0 (.m q) - drivenSensor θ u q v) else 0)]
  · rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    have lo := on.kLo p hp
    have hi := ah.port p hp
    have mono := fun {i i'} (h : i ≤ i') => sch.ev_mono box hp (i := i) (i' := i') h
    have silR : sil θ L p < L.tR :=
      lt_of_le_of_lt (sch.ev_le_rdy box hp 2) (sch.rdyBefore p hp)
    have Mlo : L.M p ≤ mlo L p := le_max_left _ _
    have tflo : L.tf ≤ mlo L p := le_max_right _ _
    have low (h1 : u.time ≤ mlo L p) (h2 : v ≤ mlo L p) (hn : ¬ Prot u p) :
        (1 / 2) * (mk θ L p (mlo L p) - mk θ L p (clp θ L p u.time)) +
          (if Prot u p then (1 / 2) * (u.x 0 (.m p) - drivenSensor θ u p v) else 0) =
          (1 / 2) * (mk θ L p (mlo L p) - mk θ L p (clp θ L p v)) := by
      simp only [hn, ↓reduceIte]
      rw [clp_low θ L h1, clp_low θ L h2]; ring
    have high (h1 : mhi θ L p ≤ u.time) (hn : ¬ Prot u p) :
        (1 / 2) * (mk θ L p (mlo L p) - mk θ L p (clp θ L p u.time)) +
          (if Prot u p then (1 / 2) * (u.x 0 (.m p) - drivenSensor θ u p v) else 0) =
          (1 / 2) * (mk θ L p (mlo L p) - mk θ L p (clp θ L p v)) := by
      simp only [hn, ↓reduceIte]
      rw [clp_high θ L h1, clp_high θ L (h1.trans hv.1)]; ring
    have pj := Prot_iff on p
    have jc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by have := on.jle; omega
    rcases k_cases (on.kle p) with h | h | h | h | h | h | h
    · have e : τ ≤ L.A p := by simpa [h, ev] using hi (by rw [h]; norm_num)
      have e1 : L.A p ≤ L.M p := mono (show 0 ≤ 1 by norm_num)
      exact low (by linarith) (by linarith) (by rw [pj, h]; omega)
    · have e : τ ≤ L.M p := by simpa [h, ev] using hi (by rw [h]; norm_num)
      exact low (by linarith) (by linarith) (by rw [pj, h]; omega)
    · rcases jc with hj | hj | hj | hj
      · have e : τ ≤ L.tf := by simpa [hj, evM] using ah.main (by rw [hj]; norm_num)
        exact low (by linarith) (by linarith) (by rw [pj, hj]; omega)
      · have pr : Prot u p := pj.2 ⟨h, Or.inl hj⟩
        have l1 : L.M p ≤ u.time := by simpa [h, ev] using lo (by rw [h]; norm_num)
        have l2 : L.tf ≤ u.time := by simpa [hj, evM] using on.jLo (by rw [hj]; norm_num)
        have h2 : τ ≤ sil θ L p := by simpa [h, ev] using hi (by rw [h]; norm_num)
        have m1 : mlo L p ≤ u.time := max_le l1 l2
        simp only [pr, ↓reduceIte]
        rw [clp_id θ L m1 (by linarith), clp_id θ L (m1.trans hv.1) (by linarith),
          on.sensor p, sensor_flow on p v, h]
        simp only [sensorTl, mk]; ring
      · have pr : Prot u p := pj.2 ⟨h, Or.inr hj⟩
        have l1 : L.M p ≤ u.time := by simpa [h, ev] using lo (by rw [h]; norm_num)
        have l2 : tE L ≤ u.time := by simpa [hj, evM] using on.jLo (by rw [hj]; norm_num)
        have l3 := sch.tfE
        have h2 : τ ≤ sil θ L p := by simpa [h, ev] using hi (by rw [h]; norm_num)
        have m1 : mlo L p ≤ u.time := max_le l1 (by linarith)
        simp only [pr, ↓reduceIte]
        rw [clp_id θ L m1 (by linarith), clp_id θ L (m1.trans hv.1) (by linarith),
          on.sensor p, sensor_flow on p v, h]
        simp only [sensorTl, mk]; ring
      · have l2 : L.tR ≤ u.time := by simpa [hj, evM] using on.jLo (by rw [hj]; norm_num)
        have h2 : u.time ≤ sil θ L p := by simpa [h, ev] using on.kHi p hp (by rw [h]; norm_num)
        linarith
    all_goals
      have s1 : sil θ L p ≤ u.time :=
        (mono (show 2 ≤ k p - 1 by omega)).trans (lo (by omega))
      have Ms : L.M p ≤ sil θ L p := mono (show 1 ≤ 2 by norm_num)
      rcases jc with hj | hj
      · have e : τ ≤ L.tf := by simpa [hj, evM] using ah.main (by rw [hj]; norm_num)
        exact low (by linarith) (by linarith) (by rw [pj, h]; omega)
      · have l2 : L.tf ≤ u.time := tf_le sch on (by omega)
        exact high (max_le (max_le (by linarith) l2) s1) (by rw [pj, h]; omega)
  · intro p _ hp
    have : ¬ Prot u p := by rw [Prot_iff on p, on.kS p hp]; omega
    simp [this]

/-- The recovery along a flow: the capped timeline rate. -/
theorem rec_flow (sch : Sch θ L rest) (box : @PhysicalBox 1 θ ε) (on : On θ L rest k j u)
    (ah : Ahead θ L k j u τ) {v : ℝ} (hv : u.time ≤ v ∧ v ≤ τ) : genB θ u v = bF θ L v := by
  have hlm : ∀ p, 0 ≤ (θ 0).lm p := fun p => (box.rates_positive 0 p).1.le
  by_cases hb : u.x 0 .b < 11 / 10
  · have hrec := recU on hb
    have e : genB θ u v = u.x 0 .b + ∑ q : Port,
        (if Prot u q then (1 / 2) * (u.x 0 (.m q) - drivenSensor θ u q v) else 0) := by
      unfold genB
      congr 1
      exact Finset.sum_congr rfl fun q _ => by simp [ProtB, hb]
    rw [e, rec_flowU sch box on ah hrec hv]
    have hU : bU θ L u.time < 11 / 10 := hrec ▸ hb
    have c := ah.clamp hU
    exact (bF_of_le θ L ((bU_mono θ L hlm hv.2).trans c.2)).symm
  · rw [genB_capped hb v]
    have r := on.recov
    have e1 : u.x 0 .b = 11 / 10 := le_antisymm (r ▸ bF_le_cap θ L _) (not_lt.1 hb)
    have e2 : 11 / 10 ≤ bU θ L u.time := by
      have := bF_le_bU θ L u.time; rw [← r] at this; linarith
    have e3 : 11 / 10 ≤ bU θ L v := e2.trans (bU_mono θ L hlm hv.1)
    rw [e1]; unfold bF; rw [min_eq_left e3]

end

section
variable {rest ε : ℝ} {k : Port → ℕ} {j : ℕ} {u : Snapshot 1} {τ : ℝ}

theorem post_final (sch : Sch θ L rest) (box : @PhysicalBox 1 θ ε) (on : On θ L rest k j u)
    (hj : j = 3) : ∀ p ∈ L.S, k p = 6 := by
  intro p hp
  by_contra h
  have h1 := on.kHi p hp (by have := on.kle p; omega)
  have h2 := sch.ev_le_rdy box hp (k p)
  have h3 := sch.rdyBefore p hp
  have h4 : L.tR ≤ u.time := by simpa [hj, evM] using on.jLo (by omega)
  linarith

theorem pre_noerr (sch : Sch θ L rest) (box : @PhysicalBox 1 θ ε) (on : On θ L rest k j u)
    (hj : j = 0) : ∀ p ∈ L.S, k p ≤ 4 := by
  intro p hp
  by_contra h
  have h1 := on.kLo p hp (by omega)
  have h2 : errD θ L p ≤ ev θ L p (k p - 1) := sch.ev_mono box hp (i := 4) (by omega)
  have h3 := sch.errAfter p hp
  have h4 : u.time ≤ L.tf := by simpa [hj, evM] using on.jHi (by omega)
  linarith

theorem tame (sch : Sch θ L rest) (box : @PhysicalBox 1 θ ε) (on : On θ L rest k j u) :
    Tame u := by
  intro hm q
  rw [on.aux q]
  have hj : j = 0 ∨ j = 3 := by
    rw [on.main] at hm
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by have := on.jle; omega) with h | h | h | h <;>
      rw [h] at hm <;> first | omega | exact absurd hm (by decide)
  by_cases hq : q ∈ L.S
  · rcases hj with hj | hj
    · have := pre_noerr sch box on hj q hq
      rcases (show k q = 0 ∨ k q = 1 ∨ k q = 2 ∨ k q = 3 ∨ k q = 4 by omega) with
        h | h | h | h | h <;> rw [h] <;> decide
    · rw [post_final sch box on hj q hq]; decide
  · rw [on.kS q hq]; decide

theorem Ahead.mono {k : Port → ℕ} {j : ℕ} {u : Snapshot 1} {τ v : ℝ}
    (ah : Ahead θ L k j u τ) (h0 : u.time ≤ v) (h1 : v ≤ τ) : Ahead θ L k j u v := by
  refine ⟨h0, fun p hp hk => h1.trans (ah.port p hp hk), fun hj => h1.trans (ah.main hj), ?_⟩
  intro hU
  obtain ⟨c1, c2⟩ := ah.clamp hU
  refine ⟨fun w hw => c1 w ⟨hw.1, hw.2.trans_le h1⟩, ?_⟩
  rcases h1.lt_or_eq with h | h
  · exact (c1 v ⟨h0, h⟩).le
  · rw [h]; exact c2

theorem charge_flow (sch : Sch θ L rest) (box : @PhysicalBox 1 θ ε) (on : On θ L rest k j u)
    (ah : Ahead θ L k j u τ) : genCharge θ u τ = mainTl θ L j τ := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by have := on.jle; omega) with h | h | h | h
  · rw [charge_pre sch box on ah h, h]; rfl
  · have hm : u.main 0 = .fast := by rw [on.main, h]; rfl
    have hq := on.charge
    rw [h] at hq
    simp only [genCharge, hm, hq, h, mainTl]
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  · have hm : u.main 0 = .slow := by rw [on.main, h]; rfl
    have hq := on.charge
    rw [h] at hq
    simp only [genCharge, hm, hq, h, mainTl, qSlow]
    have eq : (∫ v in u.time..τ, genB θ u v) = ∫ v in u.time..τ, bF θ L v := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le ah.le] at hv
      exact rec_flow sch box on ah hv
    have add := intervalIntegral.integral_add_adjacent_intervals (a := tE L) (b := u.time) (c := τ)
      ((bF_continuous θ L).intervalIntegrable (μ := volume) _ _)
      ((bF_continuous θ L).intervalIntegrable (μ := volume) _ _)
    rw [eq, mul_assoc, ← Real.exp_add, ← add]
    congr 2; ring
  · have hm : u.main 0 = .ready := by rw [on.main, h]; rfl
    have hq := on.charge
    rw [h] at hq
    have amp : drivenAmplitude u = 0 := by
      rw [amp_eq on]
      apply Finset.sum_eq_zero
      intro p hp
      rw [post_final sch box on h p hp]
      simp [rawOf, rawInputScale]
    simp only [genCharge, hm, hq, h, mainTl, amp, readyPulse]
    simp [response]

end

section
variable {rest ε : ℝ} {k : Port → ℕ} {j : ℕ} {u : Snapshot 1} {τ : ℝ}

theorem inS (on : On θ L rest k j u) {p : Port} (h : k p ≠ 0) : p ∈ L.S := by
  by_contra hp; exact h (on.kS p hp)

theorem rawScale_unit (sch : Sch θ L rest) (box : @PhysicalBox 1 θ ε) (on : On θ L rest k j u)
    (q : Port) : 0 ≤ rawScale u q ∧ rawScale u q ≤ 1 := by
  unfold rawScale
  rw [on.raw q]
  rcases k_cases (on.kle q) with h | h | h | h | h | h | h <;>
    simp only [h, rawOf, rawInputScale, le_refl, and_self, zero_le_one]
  all_goals
    have hq := inS on (show k q ≠ 0 by omega)
    have l : L.A q ≤ u.time :=
      (sch.ev_mono box hq (i := 0) (i' := k q - 1) (by omega)).trans (on.kLo q hq (by omega))
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by nlinarith [a_coarse_bounds.1])⟩

theorem busy_bounds (sch : Sch θ L rest) (on : On θ L rest k j u) {q : Port}
    (h : u.aux 0 q ≠ .ready) : 0 ≤ u.x 0 (.m q) ∧ u.x 0 (.m q) ≤ 11 / 10 := by
  refine ⟨?_, on.phys.sensor 0 q⟩
  rw [on.sensor q]
  rw [on.aux q] at h
  have e := (sch.thr q).2.1
  have e0 := (sch.thr q).1
  rcases k_cases (on.kle q) with hk | hk | hk | hk | hk | hk | hk <;> rw [hk] at h ⊢ <;>
    simp only [auxOf, ne_eq, not_true_eq_false] at h <;> simp only [sensorTl] <;>
    first | positivity | exact mul_nonneg (by linarith) (Real.exp_pos _).le

theorem work_bound (sch : Sch θ L rest) (box : @PhysicalBox 1 θ ε) (on : On θ L rest k j u)
    (hj : j = 1 ∨ j = 2) {w : ℝ} (hw : u.time ≤ w) :
    0 ≤ genWork θ u w ∧ genWork θ u w ≤ 300 := by
  have apos := a_coarse_bounds
  have e1 : Real.exp (-a * (w - u.time)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have e0 := Real.exp_pos (-a * (w - u.time))
  have mainB : 0 ≤ genMain θ u w ∧ genMain θ u w ≤ 2 := by
    rcases hj with h | h
    · have hm : u.main 0 = .fast := by rw [on.main, h]; rfl
      have hq := on.charge
      rw [h] at hq
      have q1 := on.phys.charge 0
      have q0 : 0 ≤ u.x 0 .q := by
        rw [hq]; simp only [mainTl]; exact mul_nonneg (by linarith [sch.fireB.1]) (Real.exp_pos _).le
      simp only [genMain, hm, genCharge]
      constructor
      · exact mul_nonneg (by linarith) (mul_nonneg q0 e0.le)
      · have := mul_le_mul q1 e1 e0.le (by norm_num)
        nlinarith
    · have hm : u.main 0 = .slow := by rw [on.main, h]; rfl
      simp only [genMain, hm]; norm_num
  have auxB (q : Port) : 0 ≤ (if u.aux 0 q = .ready then
      (θ 0).inputGain q * (rawScale u q * a * Real.exp (-a * (w - u.time)))
      else sensorRate θ u q * drivenSensor θ u q w) ∧ (if u.aux 0 q = .ready then
      (θ 0).inputGain q * (rawScale u q * a * Real.exp (-a * (w - u.time)))
      else sensorRate θ u q * drivenSensor θ u q w) ≤ 84 := by
    obtain ⟨-, -, -, -, gq⟩ := box.coarse_upper 0 q
    obtain ⟨lm, ls, le⟩ := box.coarse_upper 0 q |>.2
    have rates := box.rates_positive 0 q
    by_cases hr : u.aux 0 q = .ready
    · simp only [hr, ite_true]
      have g0 : 0 < (θ 0).inputGain q := by
        have he : ε < 1 := by rcases box.1 with rfl | rfl <;> norm_num
        exact positive_of_relative_box he
          (div_pos (by norm_num) (lt_of_lt_of_le (by norm_num) sensor_response_lower))
          (box.2 0 q).2.2.2.2
      obtain ⟨r0, r1⟩ := rawScale_unit sch box on q
      have t0 : 0 ≤ rawScale u q * a * Real.exp (-a * (w - u.time)) :=
        mul_nonneg (mul_nonneg r0 (by linarith)) e0.le
      have t1 : rawScale u q * a * Real.exp (-a * (w - u.time)) ≤ 7 / 5 := by
        have := mul_le_mul (mul_le_mul r1 apos.2.le (by linarith) zero_le_one) e1 e0.le
          (by norm_num)
        linarith
      constructor
      · exact mul_nonneg g0.le t0
      · have := mul_le_mul gq t1 t0 (by norm_num)
        linarith
    · simp only [hr, ite_false]
      obtain ⟨m0, m1⟩ := busy_bounds sch on hr
      have sr : 0 ≤ sensorRate θ u q ∧ sensorRate θ u q ≤ 14 := by
        unfold sensorRate protectedReadyRate
        rcases hm : u.aux 0 q with _ | _ | _ | _
        · exact absurd hm hr
        · exact ⟨rates.1.le, lm⟩
        · exact ⟨rates.2.1.le, by linarith⟩
        · exact ⟨rates.2.2.le, by linarith⟩
      have ds : drivenSensor θ u q w = u.x 0 (.m q) * Real.exp (-sensorRate θ u q * (w - u.time)) := by
        simp [drivenSensor, hr]
      have d1 : Real.exp (-sensorRate θ u q * (w - u.time)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith)
      rw [ds]
      have p0 : 0 ≤ u.x 0 (.m q) * Real.exp (-sensorRate θ u q * (w - u.time)) :=
        mul_nonneg m0 (Real.exp_pos _).le
      constructor
      · exact mul_nonneg sr.1 p0
      · have := mul_le_mul m1 d1 (Real.exp_pos _).le (by norm_num)
        have := mul_le_mul sr.2 this p0 (by norm_num)
        linarith
  have bB (q : Port) : 0 ≤ (if ProtB u q then (1 / 2) * (θ 0).lm q * drivenSensor θ u q w else 0) ∧
      (if ProtB u q then (1 / 2) * (θ 0).lm q * drivenSensor θ u q w else 0) ≤ 8 := by
    by_cases hp : ProtB u q
    · simp only [hp, ite_true]
      have hr : u.aux 0 q ≠ .ready := by rw [hp.2.1]; decide
      obtain ⟨m0, m1⟩ := busy_bounds sch on hr
      have lm := (box.coarse_upper 0 q).2.1
      have l0 := (box.rates_positive 0 q).1
      have ds : drivenSensor θ u q w = u.x 0 (.m q) * Real.exp (-(θ 0).lm q * (w - u.time)) :=
        drivenSensor_mark hp.2.1 w
      have d1 : Real.exp (-(θ 0).lm q * (w - u.time)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      rw [ds]
      have p0 : 0 ≤ u.x 0 (.m q) * Real.exp (-(θ 0).lm q * (w - u.time)) :=
        mul_nonneg m0 (Real.exp_pos _).le
      constructor
      · exact mul_nonneg (mul_nonneg (by norm_num) l0.le) p0
      · have := mul_le_mul m1 d1 (Real.exp_pos _).le (by norm_num)
        have := mul_le_mul lm this p0 (by norm_num)
        linarith
    · simp only [hp, ite_false]; norm_num
  unfold genWork genBRate
  have s1 := Finset.sum_le_sum (s := Finset.univ) fun q (_ : q ∈ Finset.univ) => (auxB q).2
  have s2 := Finset.sum_nonneg (s := Finset.univ) fun q (_ : q ∈ Finset.univ) => (auxB q).1
  have s3 := Finset.sum_le_sum (s := Finset.univ) fun q (_ : q ∈ Finset.univ) => (bB q).2
  have s4 := Finset.sum_nonneg (s := Finset.univ) fun q (_ : q ∈ Finset.univ) => (bB q).1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s1 s3
  constructor <;> push_cast at s1 s3 <;> linarith [mainB.1, mainB.2]

theorem gate_ok (sch : Sch θ L rest) (box : @PhysicalBox 1 θ ε) (on : On θ L rest k j u)
    (ah : Ahead θ L k j u τ) {v : ℝ} (hv : v ∈ Ico u.time τ) : Gate θ u v := by
  rintro ⟨p, hpB⟩
  have hp := hpB.2
  obtain ⟨hk, hj⟩ := (Prot_iff on p).1 hp
  have pS := inS on (show k p ≠ 0 by omega)
  have l1 : L.M p ≤ u.time := by simpa [hk, ev] using on.kLo p pS (by omega)
  have l2 : τ ≤ sil θ L p := by simpa [hk, ev] using ah.port p pS (by omega)
  have short := sch.markShort p
  have dur : v - u.time ≤ 1 / 45 := by unfold sil at l2; linarith [hv.2]
  refine ⟨?_, ?_⟩
  rotate_left
  · rw [rec_flow sch box on ah ⟨hv.1, hv.2.le⟩]
    have hU : bU θ L u.time < 11 / 10 := recU on hpB.1 ▸ hpB.1
    exact lt_of_le_of_lt (bF_le_bU θ L v) ((ah.clamp hU).1 v hv)
  have E := on.phys.reserve 0
  have hexp : Real.exp (-10 * (v - u.time)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hv.1])
  have hbase : 50 ≤ relax 10 100 (u.x 0 .energy) u.time v := by
    have := mul_le_mul_of_nonpos_left hexp (sub_nonpos.mpr E.2)
    dsimp [relax]; nlinarith [E.1]
  have hconv := linearConvolution_le_mass (genWork_continuous θ u)
    (by norm_num : (0 : ℝ) ≤ 10) hv.1 (fun w hw => (work_bound sch box on hj hw.1).1)
  have hmass : (∫ w in u.time..v, genWork θ u w) ≤ ∫ w in u.time..v, (300 : ℝ) :=
    intervalIntegral.integral_mono_on hv.1 ((genWork_continuous θ u).intervalIntegrable _ _)
      intervalIntegrable_const (fun w hw => (work_bound sch box on hj hw.1).2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmass
  unfold genEnergy
  nlinarith

end

section
variable {rest ε : ℝ} {k : Port → ℕ} {j : ℕ} {u : Snapshot 1} {τ : ℝ}

theorem guards_ok (sch : Sch θ L rest) (box : @PhysicalBox 1 θ ε) (on : On θ L rest k j u)
    (ah : Ahead θ L k j u τ) {v : ℝ} (hv : u.time ≤ v ∧ v < τ) :
    ThresholdGuards (fun i => (θ i).thresholds) u (genValues θ u v) := by
  have ahv := ah.mono hv.1 hv.2.le
  have T0 := on.time.1
  constructor
  · intro i
    rw [Subsingleton.elim i 0]
    have hc : genValues θ u v 0 .q = mainTl θ L j v := charge_flow sch box on ahv
    have hm := on.main
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by have := on.jle; omega) with h | h | h | h <;>
      rw [h] at hm hc <;> simp only [hm, mainOf] <;> rw [hc]
    · have e : τ ≤ L.tf := by simpa [h, evM] using ah.main (by rw [h]; norm_num)
      rw [sch.cell.fire]
      exact sch.preBelow v ⟨by linarith, by linarith⟩
    · have e : τ ≤ tE L := by simpa [h, evM] using ah.main (by rw [h]; norm_num)
      have l : L.tf ≤ u.time := by simpa [h, evM] using on.jLo (by rw [h]; norm_num)
      rw [sch.cell.fastEnd]
      simp only [mainTl]
      exact decay_above (by linarith [sch.fireB.1]) (by norm_num) (by linarith [a_coarse_bounds.1])
        (by unfold tE at e; linarith)
    · have e : τ ≤ L.tR := by simpa [h, evM] using ah.main (by rw [h]; norm_num)
      have l : tE L ≤ u.time := by simpa [h, evM] using on.jLo (by rw [h]; norm_num)
      rw [sch.cell.reopen]
      exact sch.slowAbove v ⟨by linarith, by linarith⟩
    · rw [sch.cell.fire]; simp only [mainTl]; linarith [sch.fireB.1]
  · intro i q
    rw [Subsingleton.elim i 0]
    have hs : genValues θ u v 0 (.m q) = sensorTl θ L q (k q) v := sensor_flow on q v
    have ha := on.aux q
    have rates := box.rates_positive 0 q
    obtain ⟨x0, x1, x2⟩ := sch.thr q
    rcases k_cases (on.kle q) with h | h | h | h | h | h | h <;>
      rw [h] at ha hs <;> simp only [ha, auxOf] <;> rw [hs]
    · rw [sch.cell.mark]; exact relax_lt_one (by linarith) (sch.m0 q)
    all_goals have hq := inS on (show k q ≠ 0 by omega)
    all_goals have lo := on.kLo q hq (by omega)
    all_goals have hi := fun (hk : k q < 6) => (ah.port q hq hk)
    all_goals rw [h] at lo hi
    · rw [sch.cell.mark]
      exact sch.markBelow q hq v ⟨by simpa [ev] using lo.trans hv.1,
        by linarith [show τ ≤ L.M q by simpa [ev] using hi (by norm_num)]⟩
    · rw [sch.cell.silent]
      have e : τ ≤ sil θ L q := by simpa [ev] using hi (by norm_num)
      have := decay_above (x := 1) (thr := 4 / 5) (rate := (θ 0).lm q) (d := v - L.M q)
        (by norm_num) (by norm_num) rates.1 (by unfold sil at e; linarith)
      simpa [sensorTl] using this
    · have e : τ ≤ L.A q + 1 := by simpa [ev] using hi (by norm_num)
      have e2 := (sch.order q hq).2.2.2
      have l : sil θ L q ≤ u.time := by simpa [ev] using lo
      exact decay_above (by norm_num) (x0.trans x1) rates.2.1 (by unfold errD at e2; linarith)
    · have e : τ ≤ errD θ L q := by simpa [ev] using hi (by norm_num)
      have l : sil θ L q ≤ u.time := by
        have := sch.ev_mono box hq (i := 2) (i' := 3) (by norm_num); simp only [ev] at this lo
        linarith
      exact decay_above (by norm_num) (x0.trans x1) rates.2.1 (by unfold errD at e; linarith)
    · have e : τ ≤ rdy θ L q := by simpa [ev] using hi (by norm_num)
      have l : errD θ L q ≤ u.time := by simpa [ev] using lo
      exact decay_above (x0.trans x1) x0 rates.2.2 (by unfold rdy at e; linarith)
    · rw [sch.cell.mark]
      have l : rdy θ L q ≤ u.time := by simpa [ev] using lo
      exact relax_lt_one (by linarith) (by linarith)

end

section
variable {rest ε : ℝ} {k : Port → ℕ} {j : ℕ} {u : Snapshot 1} {τ : ℝ}

/-- **A flow up to a date before every pending event.** -/
theorem flow_step (sch : Sch θ L rest) (box : @PhysicalBox 1 θ ε) (on : On θ L rest k j u)
    (ah : Ahead θ L k j u τ) (lt : u.time < τ) (hτ : τ ≤ rest) :
    Emits θ u (genAt θ u τ) [] ∧ On θ L rest k j (genAt θ u τ) := by
  have support : ∀ q o, u.raw 0 q = some o → o ≤ u.time ∧ τ ≤ o + 1 := by
    intro q o h
    rw [on.raw q] at h
    rcases k_cases (on.kle q) with hk | hk | hk | hk | hk | hk | hk <;>
      simp only [hk, rawOf, reduceCtorEq] at h
    all_goals
      have hq := inS on (show k q ≠ 0 by omega)
      obtain rfl := (Option.some.inj h).symm
      refine ⟨(sch.ev_mono box hq (i := 0) (i' := k q - 1) (by omega)).trans
        (on.kLo q hq (by omega)), ?_⟩
      exact (ah.port q hq (by omega)).trans (sch.ev_mono box hq (i := k q) (i' := 3) (by omega))
  have pend : ∀ d ∈ u.pending, τ ≤ d.due := by
    intro d hd
    obtain ⟨p, hp, hk, rfl⟩ := (on.pend d).1 hd
    have := ah.port p hp (by omega)
    rw [hk] at this
    exact this
  let f : ParameterFlow θ u (genAt θ u τ) :=
    { toFlowDynamics := genDynamics u lt (tame sch box on) support pend
        (fun v hv => gate_ok sch box on ah hv)
      guards := fun v hv => guards_ok sch box on ah ⟨hv.1, hv.2⟩ }
  refine ⟨⟨.cons (.flow f) (.nil _), rfl⟩, ?_⟩
  have phys : ParameterPhysicalInvariant θ (genAt θ u τ) := by
    have h := f.invariant_at (cell_threshold_bounds sch.cell sch.fireB) box on.phys
      (t := (genAt θ u τ).time) ⟨lt.le, le_rfl⟩
    rwa [f.at_final] at h
  exact {
    time := ⟨on.time.1.trans lt.le, hτ⟩
    kS := on.kS
    kle := on.kle
    jle := on.jle
    kLo := fun p hp hk => (on.kLo p hp hk).trans lt.le
    kHi := ah.port
    jLo := fun hj => (on.jLo hj).trans lt.le
    jHi := ah.main
    aux := on.aux
    raw := on.raw
    sensor := fun p => sensor_flow on p τ
    main := on.main
    charge := charge_flow sch box on ah
    recov := rec_flow sch box on ah ⟨ah.le, le_rfl⟩
    gains := on.gains
    nodup := on.nodup
    pend := on.pend
    phys := phys }

end

/-! ## The events -/

section
variable {rest ε : ℝ} {k : Port → ℕ} {j : ℕ} {u : Snapshot 1}

theorem On.of_port (sch : Sch θ L rest) (box : @PhysicalBox 1 θ ε) (on : On θ L rest k j u)
    {p : Port} (hp : p ∈ L.S) (hk : k p < 6) (ht : u.time = ev θ L p (k p)) (u' : Snapshot 1)
    (time : u'.time = u.time) (x : u'.x = u.x) (main : u'.main = u.main)
    (aux : ∀ q, u'.aux 0 q = if q = p then auxOf (k p + 1) else u.aux 0 q)
    (raw : ∀ q, u'.raw 0 q = if q = p then rawOf L p (k p + 1) else u.raw 0 q)
    (nodup : u'.pending.Nodup)
    (pend : ∀ d, d ∈ u'.pending ↔
      ∃ q ∈ L.S, Function.update k p (k p + 1) q = 0 ∧ d = ⟨0, q, L.A q⟩)
    (phys : ParameterPhysicalInvariant θ u')
    (cont : sensorTl θ L p (k p + 1) u.time = sensorTl θ L p (k p) u.time) :
    On θ L rest (Function.update k p (k p + 1)) j u' := by
  have upd (q : Port) : Function.update k p (k p + 1) q = if q = p then k p + 1 else k q := by
    by_cases h : q = p
    · subst h; simp
    · simp [h]
  refine {
    time := by rw [time]; exact on.time
    kS := fun q hq => by
      rw [upd]; simp only [show q ≠ p by rintro rfl; exact hq hp, ↓reduceIte]; exact on.kS q hq
    kle := fun q => by rw [upd]; split_ifs <;> [omega; exact on.kle q]
    jle := on.jle
    kLo := fun q hq h => by
      rw [time]
      by_cases e : q = p
      · subst e; simp only [Function.update_self, Nat.add_sub_cancel]; exact ht.ge
      · simp only [Function.update_of_ne e] at h ⊢; exact on.kLo q hq h
    kHi := fun q hq h => by
      rw [time]
      by_cases e : q = p
      · subst e; simp only [Function.update_self] at h ⊢
        rw [ht]; exact sch.ev_mono box hq (by omega)
      · simp only [Function.update_of_ne e] at h ⊢; exact on.kHi q hq h
    jLo := fun h => by rw [time]; exact on.jLo h
    jHi := fun h => by rw [time]; exact on.jHi h
    aux := fun q => by
      rw [aux q]
      by_cases e : q = p
      · subst e; simp
      · simp only [e, ite_false, Function.update_of_ne e]; exact on.aux q
    raw := fun q => by
      rw [raw q]
      by_cases e : q = p
      · subst e; simp
      · simp only [e, ite_false, Function.update_of_ne e]; exact on.raw q
    sensor := fun q => by
      rw [x, time]
      by_cases e : q = p
      · subst e; simp only [Function.update_self]; rw [cont]; exact on.sensor q
      · simp only [Function.update_of_ne e]; exact on.sensor q
    main := by rw [main]; exact on.main
    charge := by rw [x, time]; exact on.charge
    recov := by rw [x, time]; exact on.recov
    gains := fun q => by rw [x]; exact on.gains q
    nodup := nodup
    pend := pend
    phys := phys }

theorem On.of_main (sch : Sch θ L rest) (on : On θ L rest k j u) (hj : j < 3) (ht : u.time = evM L j) (u' : Snapshot 1)
    (time : u'.time = u.time) (x : u'.x = u.x) (main : u'.main 0 = mainOf (j + 1))
    (aux : u'.aux = u.aux) (raw : u'.raw = u.raw)
    (pend : u'.pending = u.pending ++ [])
    (phys : ParameterPhysicalInvariant θ u')
    (cont : mainTl θ L (j + 1) u.time = mainTl θ L j u.time) :
    On θ L rest k (j + 1) u' := by
  rw [List.append_nil] at pend
  exact {
    time := by rw [time]; exact on.time
    kS := on.kS
    kle := on.kle
    jle := by omega
    kLo := fun q hq h => by rw [time]; exact on.kLo q hq h
    kHi := fun q hq h => by rw [time]; exact on.kHi q hq h
    jLo := fun _ => by rw [time]; simpa using ht.ge
    jHi := fun h => by
      rw [time, ht]
      rcases (show j = 0 ∨ j = 1 by omega) with e | e <;> subst e <;> simp only [evM]
      · exact sch.tfE.le
      · exact sch.slowT.le
    aux := fun q => by rw [aux]; exact on.aux q
    raw := fun q => by rw [raw]; exact on.raw q
    sensor := fun q => by rw [x, time]; exact on.sensor q
    main := main
    charge := by rw [x, time, cont]; exact on.charge
    recov := by rw [x, time]; exact on.recov
    gains := fun q => by rw [x]; exact on.gains q
    nodup := by rw [pend]; exact on.nodup
    pend := fun d => by rw [pend]; exact on.pend d
    phys := phys }

end

/-- The number of events still ahead. -/
def rem (L : Tl) (k : Port → ℕ) (j : ℕ) : ℕ := ∑ p ∈ L.S, (6 - k p) + (3 - j)

/-- Some event is due at `t`. -/
def Due (θ : Fin 1 → Parameters) (L : Tl) (k : Port → ℕ) (j : ℕ) (t : ℝ) : Prop :=
  (∃ p ∈ L.S, k p < 6 ∧ ev θ L p (k p) = t) ∨ (j < 3 ∧ evM L j = t)

section
variable {rest ε : ℝ} {k : Port → ℕ} {j : ℕ} {u : Snapshot 1}

theorem setAux_aux' (u : Snapshot 1) (p q : Port) (m : AuxMode) :
    (setAux u 0 p m).aux 0 q = if q = p then m else u.aux 0 q := by
  simp [setAux, Function.update_apply]

theorem setRaw_raw' (u : Snapshot 1) (p q : Port) (o : Option ℝ) :
    (setRaw u 0 p o).raw 0 q = if q = p then o else u.raw 0 q := by
  simp [setRaw, Function.update_apply]

theorem rem_port {p : Port} (hp : p ∈ L.S) (hk : k p < 6) :
    rem L (Function.update k p (k p + 1)) j < rem L k j := by
  unfold rem
  have : ∑ q ∈ L.S, (6 - Function.update k p (k p + 1) q) < ∑ q ∈ L.S, (6 - k q) := by
    apply Finset.sum_lt_sum
    · intro q _
      by_cases e : q = p
      · subst e; simp only [Function.update_self]; omega
      · simp [Function.update_of_ne e]
    · exact ⟨p, hp, by simp only [Function.update_self]; omega⟩
  omega

theorem pend_same {p : Port} (on : On θ L rest k j u) (hk : k p ≠ 0) (d : Delivery 1) :
    d ∈ u.pending ↔ ∃ q ∈ L.S, Function.update k p (k p + 1) q = 0 ∧ d = ⟨0, q, L.A q⟩ := by
  rw [on.pend d]
  constructor
  · rintro ⟨q, hq, h0, rfl⟩
    refine ⟨q, hq, ?_, rfl⟩
    by_cases e : q = p
    · subst e; exact absurd h0 hk
    · simpa [Function.update_of_ne e] using h0
  · rintro ⟨q, hq, h0, rfl⟩
    refine ⟨q, hq, ?_, rfl⟩
    by_cases e : q = p
    · subst e; simp at h0
    · simpa [Function.update_of_ne e] using h0

theorem port_done (_ : True) {p : Port} {u' : Snapshot 1} (hp : p ∈ L.S) (hk : k p < 6)
    (jmp : ParameterJump θ (fun _ _ => []) u u') (em : jmp.emissions = [])
    (h : On θ L rest (Function.update k p (k p + 1)) j u') :
    ∃ u' k' j', Emits θ u u' (if j = 0 ∧ j' = 1 then [(0, L.tf)] else []) ∧
      On θ L rest k' j' u' ∧ rem L k' j' < rem L k j ∧ (j' = j ∨ j' = j + 1) := by
  refine ⟨u', _, j, ?_, h, ?_, Or.inl rfl⟩
  · have : ¬ (j = 0 ∧ j = 1) := by omega
    simp only [this, ↓reduceIte]
    rw [← em]; exact Emits.jump jmp
  · unfold rem
    have := rem_port (L := L) (j := j) hp hk
    unfold rem at this
    exact this

theorem main_done {u' : Snapshot 1} (hj : j < 3)
    (jmp : ParameterJump θ (fun _ _ => []) u u')
    (em : jmp.emissions = if j = 0 then [(0, L.tf)] else [])
    (h : On θ L rest k (j + 1) u') :
    ∃ u' k' j', Emits θ u u' (if j = 0 ∧ j' = 1 then [(0, L.tf)] else []) ∧
      On θ L rest k' j' u' ∧ rem L k' j' < rem L k j ∧ (j' = j ∨ j' = j + 1) := by
  refine ⟨u', k, j + 1, ?_, h, by unfold rem; omega, Or.inr rfl⟩
  have e : (j = 0 ∧ j + 1 = 1) ↔ j = 0 := by omega
  simp only [e]
  rw [← em]; exact Emits.jump jmp

/-- **One due event.** -/
theorem jump_step (sch : Sch θ L rest) (box : @PhysicalBox 1 θ ε) (on : On θ L rest k j u)
    (due : Due θ L k j u.time) :
    ∃ u' k' j', Emits θ u u' (if j = 0 ∧ j' = 1 then [(0, L.tf)] else []) ∧
      On θ L rest k' j' u' ∧ rem L k' j' < rem L k j ∧ (j' = j ∨ j' = j + 1) := by
  rcases due with ⟨p, hp, hk, he⟩ | ⟨hj, he⟩
  · have rates := box.rates_positive 0 p
    obtain ⟨x0, x1, x2⟩ := sch.thr p
    have hx := on.sensor p
    have ha := on.aux p
    have hr := on.raw p
    have mono := fun {i i'} (h : i ≤ i') => sch.ev_mono box hp (i := i) (i' := i') h
    rcases (show k p = 0 ∨ k p = 1 ∨ k p = 2 ∨ k p = 3 ∨ k p = 4 ∨ k p = 5 by omega) with
      h | h | h | h | h | h <;> rw [h] at hx ha hr he
    · -- arrival
      have hd : (⟨0, p, L.A p⟩ : Delivery 1) ∈ u.pending := (on.pend _).2 ⟨p, hp, h, rfl⟩
      obtain ⟨before, after, hq⟩ := List.append_of_mem hd
      have tA : L.A p = u.time := by simpa [ev] using he
      let jmp : ParameterJump θ (fun _ _ => []) u
          { (setRaw u 0 p (some u.time)) with pending := before ++ after } :=
        .arrive u ⟨0, p, L.A p⟩ before after hq tA (by simpa [rawOf] using hr)
      have nd := List.nodup_middle.1 (hq ▸ on.nodup)
      refine port_done trivial hp hk jmp rfl (on.of_port sch box hp hk (by rw [h]; exact he.symm) _
        rfl rfl rfl ?_ ?_ (List.Nodup.of_cons nd) ?_ (ParameterJump.physical_invariant jmp on.phys) ?_)
      · intro q
        show u.aux 0 q = _
        by_cases e : q = p
        · subst e; simp [ha, h, auxOf]
        · simp [e]
      · intro q
        show (setRaw u 0 p (some u.time)).raw 0 q = _
        rw [setRaw_raw']
        by_cases e : q = p
        · subst e; simp [h, rawOf, tA]
        · simp [e]
      · intro d
        show d ∈ before ++ after ↔ _
        have notin := (List.nodup_cons.1 nd).1
        constructor
        · intro hd'
          have hne : d ≠ ⟨0, p, L.A p⟩ := fun e => notin (e ▸ hd')
          have hmem : d ∈ u.pending := by rw [hq]; simp at hd' ⊢; tauto
          obtain ⟨q, hqS, h0, rfl⟩ := (on.pend d).1 hmem
          have qp : q ≠ p := by rintro rfl; exact hne rfl
          exact ⟨q, hqS, by simpa [Function.update_of_ne qp] using h0, rfl⟩
        · rintro ⟨q, hqS, h0, rfl⟩
          have qp : q ≠ p := by rintro rfl; simp [h] at h0
          have hmem := (on.pend _).2 ⟨q, hqS, by simpa [Function.update_of_ne qp] using h0, rfl⟩
          rw [hq] at hmem
          simp only [List.mem_append, List.mem_cons] at hmem ⊢
          rcases hmem with m | m | m
          · exact Or.inl m
          · exact absurd (congrArg Delivery.port m) qp
          · exact Or.inr m
      · rw [h]; simp only [sensorTl, mA]; rw [← tA, auxPulse_initial]
    · -- MARK
      have tM : L.M p = u.time := by simpa [ev] using he
      let jmp : ParameterJump θ (fun _ _ => []) u (setAux u 0 p .mark) :=
        .mark u 0 p (by rw [ha]; rfl) (by rw [hx, sch.cell.mark p, ← tM]; exact sch.markAt p hp)
      refine port_done trivial hp hk jmp rfl (on.of_port sch box hp hk (by rw [h]; exact he.symm) _
        rfl rfl rfl ?_ ?_ (by exact on.nodup) (fun d => by exact pend_same on (by omega) d)
        (ParameterJump.physical_invariant jmp on.phys) ?_)
      · intro q; rw [setAux_aux', h]; rfl
      · intro q
        show u.raw 0 q = _
        by_cases e : q = p
        · subst e; simp [hr, h, rawOf]
        · simp [e]
      · rw [h]; simp only [sensorTl]; rw [← tM, sub_self, mul_zero, Real.exp_zero]
        rw [tM]; exact (sch.markAt p hp ▸ tM ▸ rfl)
    · -- SILENT
      have tS : sil θ L p = u.time := by simpa [ev] using he
      have g : sensorTl θ L p 2 u.time = 4 / 5 := by
        simp only [sensorTl]; rw [← tS]; unfold sil
        have := decay_at (x := 1) (thr := 4 / 5) (rate := (θ 0).lm p) one_pos (by norm_num) rates.1
        rw [one_mul] at this
        rw [show L.M p + decayTime 1 (4 / 5) ((θ 0).lm p) - L.M p =
          decayTime 1 (4 / 5) ((θ 0).lm p) by ring]
        exact this
      let jmp : ParameterJump θ (fun _ _ => []) u (setAux u 0 p .silent) :=
        .silent u 0 p (by rw [ha]; rfl) (by rw [hx, sch.cell.silent p]; exact g)
      refine port_done trivial hp hk jmp rfl (on.of_port sch box hp hk (by rw [h]; exact he.symm) _
        rfl rfl rfl ?_ ?_ (by exact on.nodup) (fun d => by exact pend_same on (by omega) d)
        (ParameterJump.physical_invariant jmp on.phys) ?_)
      · intro q; rw [setAux_aux', h]; rfl
      · intro q
        show u.raw 0 q = _
        by_cases e : q = p
        · subst e; simp [hr, h, rawOf]
        · simp [e]
      · rw [h, g]; simp only [sensorTl]; rw [← tS, sub_self, mul_zero, Real.exp_zero, mul_one]
    · -- end of the pulse
      have tE1 : u.time = L.A p + 1 := by simpa [ev] using he.symm
      let jmp : ParameterJump θ (fun _ _ => []) u (setRaw u 0 p none) :=
        .rawEnd u 0 p (L.A p) (by rw [hr]; rfl) tE1
      refine port_done trivial hp hk jmp rfl (on.of_port sch box hp hk (by rw [h]; exact he.symm) _
        rfl rfl rfl ?_ ?_ (by exact on.nodup) (fun d => by exact pend_same on (by omega) d)
        (ParameterJump.physical_invariant jmp on.phys) ?_)
      · intro q
        show u.aux 0 q = _
        by_cases e : q = p
        · subst e; simp [ha, h, auxOf]
        · simp [e]
      · intro q; rw [setRaw_raw', h]; rfl
      · rw [h]; rfl
    · -- ERROR
      have tR' : errD θ L p = u.time := by simpa [ev] using he
      have g : sensorTl θ L p 4 u.time = (θ 0).thresholds.error p := by
        simp only [sensorTl]; rw [← tR']; unfold errD
        have := decay_at (x := 4 / 5) (thr := (θ 0).thresholds.error p) (rate := (θ 0).ls p)
          (by norm_num) (x0.trans x1) rates.2.1
        rw [show sil θ L p + decayTime (4 / 5) ((θ 0).thresholds.error p) ((θ 0).ls p) - sil θ L p =
          decayTime (4 / 5) ((θ 0).thresholds.error p) ((θ 0).ls p) by ring]
        exact this
      let jmp : ParameterJump θ (fun _ _ => []) u (setAux u 0 p .error) :=
        .error u 0 p (by rw [ha]; rfl) (by rw [hx]; exact g)
      refine port_done trivial hp hk jmp rfl (on.of_port sch box hp hk (by rw [h]; exact he.symm) _
        rfl rfl rfl ?_ ?_ (by exact on.nodup) (fun d => by exact pend_same on (by omega) d)
        (ParameterJump.physical_invariant jmp on.phys) ?_)
      · intro q; rw [setAux_aux', h]; rfl
      · intro q
        show u.raw 0 q = _
        by_cases e : q = p
        · subst e; simp [hr, h, rawOf]
        · simp [e]
      · rw [h, g]; simp only [sensorTl]; rw [← tR', sub_self, mul_zero, Real.exp_zero, mul_one]
    · -- READY
      have tY : rdy θ L p = u.time := by simpa [ev] using he
      have g : sensorTl θ L p 5 u.time = (θ 0).thresholds.auxReady p := by
        simp only [sensorTl]; rw [← tY]; unfold rdy
        have := decay_at (x := (θ 0).thresholds.error p) (thr := (θ 0).thresholds.auxReady p)
          (rate := (θ 0).le p) (x0.trans x1) x0 rates.2.2
        rw [show errD θ L p + decayTime ((θ 0).thresholds.error p) ((θ 0).thresholds.auxReady p)
          ((θ 0).le p) - errD θ L p = decayTime ((θ 0).thresholds.error p)
          ((θ 0).thresholds.auxReady p) ((θ 0).le p) by ring]
        exact this
      let jmp : ParameterJump θ (fun _ _ => []) u (setAux u 0 p .ready) :=
        .auxReady u 0 p (by rw [ha]; rfl) (by rw [hx]; exact g)
      refine port_done trivial hp hk jmp rfl (on.of_port sch box hp hk (by rw [h]; exact he.symm) _
        rfl rfl rfl ?_ ?_ (by exact on.nodup) (fun d => by exact pend_same on (by omega) d)
        (ParameterJump.physical_invariant jmp on.phys) ?_)
      · intro q; rw [setAux_aux', h]; rfl
      · intro q
        show u.raw 0 q = _
        by_cases e : q = p
        · subst e; simp [hr, h, rawOf]
        · simp [e]
      · rw [h, g]; simp only [sensorTl]; rw [← tY, relax_initial]
  · have hm := on.main
    have hq := on.charge
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with h | h | h <;> rw [h] at hm hq he
    · -- FIRE
      have tF : L.tf = u.time := by simpa [evM] using he
      have g : u.x 0 .q = (θ 0).thresholds.fire := by
        rw [hq, sch.cell.fire]; simp only [mainTl]; rw [← tF]; exact sch.preAt
      let jmp : ParameterJump θ (fun _ _ => []) u
          { (setMain u 0 .fast) with pending := u.pending ++ (fun (_ : Fin 1) (_ : ℝ) => ([] : List (Delivery 1))) 0 u.time } :=
        .fire u 0 (by rw [hm]; rfl) g
      have hj' : j = 0 := h
      subst hj'
      refine main_done hj jmp (by simp [jmp, ParameterJump.emissions, tF]) (on.of_main sch hj
        (by rw [← tF]; rfl) _ rfl rfl (by simp [setMain]; rfl) rfl rfl rfl
        (ParameterJump.physical_invariant jmp on.phys) ?_)
      simp only [mainTl]; rw [← tF, sub_self, mul_zero, Real.exp_zero, mul_one, sch.preAt]
    · -- end of FAST
      have tF : tE L = u.time := by simpa [evM] using he
      have g : u.x 0 .q = (θ 0).thresholds.fastEnd := by
        rw [hq, sch.cell.fastEnd]; simp only [mainTl]; rw [← tF]; unfold tE
        have := decay_at (x := L.level) (thr := 1 / 4) (rate := a) (by linarith [sch.fireB.1])
          (by norm_num) (by linarith [a_coarse_bounds.1])
        rw [show L.tf + decayTime L.level (1 / 4) a - L.tf = decayTime L.level (1 / 4) a by ring]
        exact this
      let jmp : ParameterJump θ (fun _ _ => []) u (setMain u 0 .slow) := .fastEnd u 0 (by rw [hm]; rfl) g
      subst h
      refine main_done hj jmp (by simp [jmp, ParameterJump.emissions]) (on.of_main sch hj
        (by rw [← tF]; rfl) _ rfl rfl (by simp [setMain]; rfl) rfl rfl (by simp [setMain])
        (ParameterJump.physical_invariant jmp on.phys) ?_)
      rw [← hq, g, sch.cell.fastEnd]; simp only [mainTl, qSlow]; rw [← tF]; simp
    · -- reopening
      have tF : L.tR = u.time := by simpa [evM] using he
      have g : u.x 0 .q = (θ 0).thresholds.reopen := by
        rw [hq, sch.cell.reopen]; simp only [mainTl]; rw [← tF]; exact sch.slowAt
      let jmp : ParameterJump θ (fun _ _ => []) u (setMain u 0 .ready) := .reopen u 0 (by rw [hm]; rfl) g
      subst h
      refine main_done hj jmp (by simp [jmp, ParameterJump.emissions]) (on.of_main sch hj
        (by rw [← tF]; rfl) _ rfl rfl (by simp [setMain]; rfl) rfl rfl (by simp [setMain])
        (ParameterJump.physical_invariant jmp on.phys) ?_)
      rw [← hq, g, sch.cell.reopen]; rfl
end

/-! ## The run -/

section
variable {rest ε : ℝ}

theorem emit_comb {j j' : ℕ} (h : j' = j ∨ j' = j + 1) (l : List (Fin 1 × ℝ)) :
    (if j = 0 ∧ j' = 1 then l else []) ++ (if j' = 0 then l else []) = if j = 0 then l else [] := by
  rcases h with rfl | rfl
  · by_cases h0 : j' = 0
    · subst h0; simp
    · simp [h0]
  · by_cases h0 : j = 0
    · subst h0; simp
    · simp [h0]

theorem not_pre_at_rest (sch : Sch θ L rest) {k : Port → ℕ} {j : ℕ} {u : Snapshot 1}
    (on : On θ L rest k j u) (ht : u.time = rest) : j ≠ 0 := by
  rintro rfl
  have := on.jHi (by norm_num)
  simp only [evM] at this
  linarith [sch.tfE, sch.slowT, sch.tRrest]

/-- **The run to the horizon.** -/
theorem run (sch : Sch θ L rest) (box : @PhysicalBox 1 θ ε) (n : ℕ) :
    ∀ {k : Port → ℕ} {j : ℕ} {u : Snapshot 1}, On θ L rest k j u →
      2 * rem L k j + (if bU θ L u.time < 11 / 10 then 1 else 0) = n →
      ∃ v k' j', Emits θ u v (if j = 0 then [(0, L.tf)] else []) ∧ On θ L rest k' j' v ∧
        v.time = rest := by
  have hlm : ∀ p, 0 ≤ (θ 0).lm p := fun p => (box.rates_positive 0 p).1.le
  have flag1 : ∀ t, (if bU θ L t < 11 / 10 then 1 else 0) ≤ 1 := fun t => by split_ifs <;> omega
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro k j u on hn
  -- after one due event
  have afterJump : ∀ {u : Snapshot 1}, On θ L rest k j u → Due θ L k j u.time →
      ∃ v k' j', Emits θ u v (if j = 0 then [(0, L.tf)] else []) ∧ On θ L rest k' j' v ∧
        v.time = rest := by
    intro u on due
    obtain ⟨u', k', j', em, on', less, step⟩ := jump_step sch box on due
    have f1 := flag1 u'.time
    have f0 : 0 ≤ (if bU θ L u.time < 11 / 10 then 1 else 0) := Nat.zero_le _
    obtain ⟨v, k'', j'', em', on'', date⟩ := ih _ (by omega) on' rfl
    exact ⟨v, k'', j'', by rw [← emit_comb step]; exact em.append em', on'', date⟩
  by_cases due : Due θ L k j u.time
  · exact afterJump on due
  rcases on.time.2.eq_or_lt with done | early
  · refine ⟨u, k, j, ?_, on, done⟩
    simp only [not_pre_at_rest sch on done, ↓reduceIte]
    exact ⟨.nil u, rfl⟩
  -- the next event date
  let D : Finset ℝ := insert rest (((L.S.filter (fun p => k p < 6)).image
    (fun p => ev θ L p (k p))) ∪ (if j < 3 then {evM L j} else ∅))
  have hne : D.Nonempty := ⟨rest, Finset.mem_insert_self _ _⟩
  set τ := D.min' hne with hτ
  have mem : τ ∈ D := Finset.min'_mem D hne
  have portLe : ∀ p ∈ L.S, k p < 6 → τ ≤ ev θ L p (k p) := fun p hp hk =>
    Finset.min'_le D _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hp, hk⟩))))
  have mainLe : j < 3 → τ ≤ evM L j := fun hj => Finset.min'_le D _ (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (by simp [hj])))
  have restLe : τ ≤ rest := Finset.min'_le D _ (Finset.mem_insert_self _ _)
  have later : u.time < τ := by
    simp only [D, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at mem
    rcases mem with h | ⟨p, ⟨hp, hk⟩, h⟩ | h
    · rw [h]; exact early
    · rw [← h]
      exact lt_of_le_of_ne (on.kHi p hp hk) (fun e => due (Or.inl ⟨p, hp, hk, e.symm⟩))
    · by_cases hj : j < 3
      · simp only [hj, ↓reduceIte, Finset.mem_singleton] at h
        rw [h]
        exact lt_of_le_of_ne (on.jHi hj) (fun e => due (Or.inr ⟨hj, e.symm⟩))
      · simp [hj] at h
  by_cases cross : bU θ L u.time < 11 / 10 ∧ 11 / 10 ≤ bU θ L τ
  · -- the uncapped recovery reaches the cap before the next event: flow to that date first
    obtain ⟨c, c1, c2, c3, c4⟩ := first_hit (bU_continuous θ L) later.le cross.1 cross.2
    have ahc : Ahead θ L k j u c :=
      ⟨c1.le, fun p hp hk => c2.trans (portLe p hp hk), fun hj => c2.trans (mainLe hj),
        fun _ => ⟨c4, c3.le⟩⟩
    obtain ⟨em, on'⟩ := flow_step sch box on ahc c1 (c2.trans restLe)
    have hflag : (if bU θ L (genAt θ u c).time < 11 / 10 then 1 else 0) = 0 := by
      show (if bU θ L c < 11 / 10 then 1 else 0) = 0
      rw [c3]; norm_num
    have hflag0 : (if bU θ L u.time < 11 / 10 then 1 else 0) = 1 := by simp [cross.1]
    obtain ⟨v, k', j', em', on'', date⟩ := ih (2 * rem L k j) (by omega) on' (by rw [hflag]; ring)
    exact ⟨v, k', j', by simpa using em.append em', on'', date⟩
  have ah : Ahead θ L k j u τ := by
    refine ⟨later.le, portLe, mainLe, fun hU => ?_⟩
    have hτ : bU θ L τ < 11 / 10 := by
      by_contra h; exact cross ⟨hU, not_lt.1 h⟩
    exact ⟨fun v hv => lt_of_le_of_lt (bU_mono θ L hlm hv.2.le) hτ, hτ.le⟩
  obtain ⟨em, on'⟩ := flow_step sch box on ah later restLe
  rcases restLe.eq_or_lt with atRest | beforeRest
  · refine ⟨genAt θ u τ, k, j, ?_, on', atRest⟩
    simp only [not_pre_at_rest sch on' atRest, ↓reduceIte]
    exact em
  · have due' : Due θ L k j (genAt θ u τ).time := by
      show Due θ L k j τ
      simp only [D, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at mem
      rcases mem with h | ⟨p, ⟨hp, hk⟩, h⟩ | h
      · exact absurd h beforeRest.ne
      · exact Or.inl ⟨p, hp, hk, h⟩
      · by_cases hj : j < 3
        · simp only [hj, ↓reduceIte, Finset.mem_singleton] at h
          exact Or.inr ⟨hj, h.symm⟩
        · simp [hj] at h
    obtain ⟨v, k', j', em', on'', date⟩ := afterJump on' due'
    exact ⟨v, k', j', by simpa using em.append em', on'', date⟩

end

end RecursiveLearning.Native.M4.Skew
