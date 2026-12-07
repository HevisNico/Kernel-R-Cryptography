import M5.CellT

/-! # M5c: decidable cell-level timing certificates on rational intervals

A **local certificate** describes one cell's batch by rational intervals: an arrival interval
`A q` and a gain interval `G q` for every pulsed slot `q`, a leader `p0` with an upper latency
`hi`, a FIRE lower-bound date `T`, a late allowance `Λ` and a window `[W0, W1]`.
`skewOK` / `sameOK` are `Bool`-valued checks in `ℚ` (rational Taylor enclosures of the unit
response, twelve terms), decided by `decide +kernel`; `skewOK_sound` / `sameOK_sound` lift a
passing check to `TimingT` for **every** arrival and gain in the intervals and every FIRE level of
the ±0.3 % box. -/

namespace RecursiveLearning.Native.M4.Cert
open KernelR.Hybrid RecursiveLearning.Native RecursiveLearning.Native.M4
  RecursiveLearning.Native.M4.Skew

/-! ## Rational enclosures of `exp` and of the unit response -/

/-- Twelve Taylor terms. -/
def expPoly (x : ℚ) : ℚ := ∑ i ∈ Finset.range 12, x ^ i / (i.factorial : ℚ)
/-- The remainder bound of `Real.exp_bound` (`n = 12`). -/
def expErr (x : ℚ) : ℚ := |x| ^ 12 * (13 / ((Nat.factorial 12 : ℚ) * 12))

theorem cast_poly (x : ℚ) : ((expPoly x : ℚ) : ℝ) =
    ∑ i ∈ Finset.range 12, (x : ℝ) ^ i / (i.factorial : ℝ) := by
  unfold expPoly; push_cast; rfl

theorem cast_err (x : ℚ) : ((expErr x : ℚ) : ℝ) =
    |(x : ℝ)| ^ 12 * (((12 : ℕ).succ : ℝ) / (((12 : ℕ).factorial : ℝ) * (12 : ℕ))) := by
  unfold expErr; push_cast; norm_num

theorem exp_le_Q {x : ℚ} (hx : |x| ≤ 1) : Real.exp x ≤ ((expPoly x + expErr x : ℚ) : ℝ) := by
  have hx' : |(x : ℝ)| ≤ 1 := by exact_mod_cast hx
  have := Real.exp_bound hx' (n := 12) (by norm_num)
  rw [Rat.cast_add, cast_poly, cast_err]
  linarith [(abs_sub_le_iff.mp this).1]

theorem Q_le_exp {x : ℚ} (hx : |x| ≤ 1) : ((expPoly x - expErr x : ℚ) : ℝ) ≤ Real.exp x := by
  have hx' : |(x : ℝ)| ≤ 1 := by exact_mod_cast hx
  have := Real.exp_bound hx' (n := 12) (by norm_num)
  rw [Rat.cast_sub, cast_poly, cast_err]
  linarith [(abs_sub_le_iff.mp this).2]

/-- Enclosures of `exp x` for `|x| ≤ 2`, by squaring the half-argument enclosure. -/
def eHi (x : ℚ) : ℚ := (expPoly (x / 2) + expErr (x / 2)) ^ 2
def eLo (x : ℚ) : ℚ := (max 0 (expPoly (x / 2) - expErr (x / 2))) ^ 2

theorem exp_le_eHi {x : ℚ} (hx : |x| ≤ 2) : Real.exp x ≤ (eHi x : ℝ) := by
  have h2 : |x / 2| ≤ 1 := by rw [abs_div]; norm_num; linarith
  have e := exp_le_Q h2
  have : Real.exp x = Real.exp ((x / 2 : ℚ) : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  rw [this]; unfold eHi; push_cast at e ⊢
  exact pow_le_pow_left₀ (Real.exp_pos _).le e 2

theorem eLo_le_exp {x : ℚ} (hx : |x| ≤ 2) : (eLo x : ℝ) ≤ Real.exp x := by
  have h2 : |x / 2| ≤ 1 := by rw [abs_div]; norm_num; linarith
  have e := Q_le_exp h2
  have : Real.exp x = Real.exp ((x / 2 : ℚ) : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  rw [this]; unfold eLo
  have m : ((max 0 (expPoly (x / 2) - expErr (x / 2)) : ℚ) : ℝ) ≤ Real.exp ((x / 2 : ℚ) : ℝ) := by
    push_cast; exact max_le (Real.exp_pos _).le (by push_cast at e; exact e)
  push_cast at m ⊢
  exact pow_le_pow_left₀ (le_max_left _ _) m 2

theorem abs_le_two_of {c u : ℚ} (hc0 : 0 ≤ c) (hc : c ≤ 2) (h0 : 0 ≤ u)
    (h1 : u ≤ 1) : |-c * u| ≤ 2 := by
  have : c * u ≤ 2 := by nlinarith
  rw [abs_le]; constructor <;> nlinarith

/-- Upper enclosure of `response u` (`0 ≤ u ≤ 1`). -/
def respHi (u : ℚ) : ℚ := 15642 / 10000 * (eHi (-(1 / 2) * u) - eLo (-(1386295 / 1000000) * u))

/-- Lower enclosure of `response u` (`0 ≤ u ≤ 1`). -/
def respLo (u : ℚ) : ℚ :=
  if eHi (-(1386294 / 1000000) * u) ≤ eLo (-(1 / 2) * u) then
    15641 / 10000 * (eLo (-(1 / 2) * u) - eHi (-(1386294 / 1000000) * u))
  else 0

theorem response_le_respHi {u : ℚ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    response u ≤ (respHi u : ℝ) := by
  have := resp_le (u := (u : ℝ)) (by exact_mod_cast h0)
    (e1 := (eHi (-(1 / 2) * u) : ℝ)) (e2 := (eLo (-(1386295 / 1000000) * u) : ℝ))
    (by have := exp_le_eHi (abs_le_two_of (c := 1 / 2) (by norm_num) (by norm_num) h0 h1)
        push_cast at this ⊢; exact this)
    (by have := eLo_le_exp (abs_le_two_of (c := 1386295 / 1000000) (by norm_num) (by norm_num) h0 h1)
        push_cast at this ⊢; exact this)
  unfold respHi; push_cast at this ⊢; exact this

theorem respLo_le_response {u : ℚ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    (respLo u : ℝ) ≤ response u := by
  unfold respLo
  split_ifs with h
  · have := le_resp (u := (u : ℝ)) (by exact_mod_cast h0)
      (e1 := (eLo (-(1 / 2) * u) : ℝ)) (e2 := (eHi (-(1386294 / 1000000) * u) : ℝ))
      (by have := eLo_le_exp (abs_le_two_of (c := 1 / 2) (by norm_num) (by norm_num) h0 h1)
          push_cast at this ⊢; exact this)
      (by have := exp_le_eHi (abs_le_two_of (c := 1386294 / 1000000) (by norm_num) (by norm_num) h0 h1)
          push_cast at this ⊢; exact this)
      (by exact_mod_cast h)
    push_cast at this ⊢; exact this
  · push_cast; exact response_nonnegative (by exact_mod_cast h0)

/-- Upper enclosure of `R u` for `u ≤ 1`. -/
def RHi (u : ℚ) : ℚ := if u ≤ 0 then 0 else respHi u

theorem R_le_RHi {u : ℚ} (h1 : u ≤ 1) : R u ≤ (RHi u : ℝ) := by
  unfold RHi
  split_ifs with h
  · rw [R_nonpos (by exact_mod_cast h)]; simp
  · push Not at h
    rw [R_pulse (by exact_mod_cast h.le) (by exact_mod_cast h1)]
    exact response_le_respHi h.le h1

theorem respLo_nonneg (u : ℚ) : 0 ≤ respLo u := by
  unfold respLo; split_ifs with h
  · exact mul_nonneg (by norm_num) (sub_nonneg.2 h)
  · exact le_rfl

/-- Lower enclosure of `R u` for `u ≤ 1`. -/
def RLo (u : ℚ) : ℚ := if u ≤ 0 then 0 else respLo u

theorem RLo_nonneg (u : ℚ) : 0 ≤ RLo u := by
  unfold RLo; split_ifs
  · exact le_rfl
  · exact respLo_nonneg u

theorem RLo_le_R {u : ℚ} (h1 : u ≤ 1) : (RLo u : ℝ) ≤ R u := by
  unfold RLo
  split_ifs with h
  · simp only [Rat.cast_zero]; exact R_nonneg _
  · push Not at h
    rw [R_pulse (by exact_mod_cast h.le) (by exact_mod_cast h1)]
    exact respLo_le_response h.le h1

/-! ## The local certificate of one batch -/

/-- One slot of a batch: pulsed or not, arrival interval, gain interval. -/
structure Slot where
  on : Bool
  alo : ℚ
  ahi : ℚ
  glo : ℚ
  ghi : ℚ
  deriving DecidableEq, Repr

/-- A batch: the three slots of a cell. -/
abbrev Batch := Port → Slot

/-- Sum over the pulsed slots. -/
def sumOn (B : Batch) (f : Slot → ℚ) : ℚ :=
  (if (B 0).on then f (B 0) else 0) + (if (B 1).on then f (B 1) else 0) +
    (if (B 2).on then f (B 2) else 0)

/-- Sum over the pulsed slots, indexed. -/
def sumIdx (B : Batch) (f : Port → ℚ) : ℚ :=
  (if (B 0).on then f 0 else 0) + (if (B 1).on then f 1 else 0) + (if (B 2).on then f 2 else 0)

/-- The summed lower bound of the drive at `a p0 + hi`: the leader's own term exactly, every other
pulsed slot by its worst arrival (dropped when its argument may leave the pulse). -/
def aboveSum (B : Batch) (p0 : Port) (hi : ℚ) : ℚ :=
  sumIdx B fun q => if q = p0 then (B q).glo * respLo hi
    else if (B p0).ahi + hi - (B q).alo ≤ 1 then (B q).glo * RLo ((B p0).alo + hi - (B q).ahi)
    else 0

/-- Every pulsed slot satisfies `c`. -/
def allOn (B : Batch) (c : Slot → Bool) : Bool :=
  (!(B 0).on || c (B 0)) && (!(B 1).on || c (B 1)) && (!(B 2).on || c (B 2))

/-- **The skewed certificate** (decidable). -/
def skewOK (B : Batch) (p0 : Port) (lead : Bool) (hi T Λ W0 W1 : ℚ) : Bool :=
  (B p0).on &&
  (!lead || (B 0).on && decide ((B 0).ahi + 1 / 20 ≤ T) || (B 1).on && decide ((B 1).ahi + 1 / 20 ≤ T) ||
    (B 2).on && decide ((B 2).ahi + 1 / 20 ≤ T)) &&
  allOn B (fun c => decide (T - c.alo ≤ 1) && decide ((B p0).ahi + hi < c.alo + 6 / 5) &&
    decide (c.ahi ≤ T + Λ) && decide (0 ≤ c.glo) && decide (c.glo ≤ c.ghi)) &&
  decide (0 ≤ hi) && decide (hi ≤ 1) &&
  decide (1 / 10 + 1 / 10000 + sumOn B (fun c => c.ghi * RHi (T - c.alo)) < 997 / 1000) &&
  decide (1003 / 1000 ≤ 1 / 10 + aboveSum B p0 hi) &&
  decide (W0 ≤ T) && decide ((B p0).ahi + hi ≤ W1)

/-- **The same-date certificate** (decidable): every pulsed slot arrives at `t`. -/
def sameOK (B : Batch) (fires : Bool) (t lo hi W0 W1 : ℚ) : Bool :=
  allOn B (fun c => decide (c.alo = t) && decide (c.ahi = t) && decide (0 ≤ c.glo) &&
    decide (c.glo ≤ c.ghi)) &&
  (!fires || (decide (0 ≤ lo) && decide (lo ≤ 1) && decide (0 ≤ hi) && decide (hi ≤ 1) &&
    decide (1 / 10 + 1 / 10000 + sumOn B (fun c => c.ghi) * respHi lo < 997 / 1000) &&
    decide (1003 / 1000 ≤ 1 / 10 + sumOn B (fun c => c.glo) * respLo hi) &&
    decide (W0 ≤ t + lo) && decide (t + hi ≤ W1)))

/-- **The single-slot certificate** (decidable): only slot `q` is pulsed, at a date in its
interval. -/
def singleOK (B : Batch) (q : Port) (fires : Bool) (lo hi W0 W1 : ℚ) : Bool :=
  (B q).on && allOn B (fun c => decide (c = B q)) &&
  ((q = 0 || !(B 0).on) && (q = 1 || !(B 1).on) && (q = 2 || !(B 2).on)) &&
  decide (0 ≤ (B q).glo) && decide ((B q).glo ≤ (B q).ghi) &&
  (!fires || (decide (0 ≤ lo) && decide (lo ≤ 1) && decide (0 ≤ hi) && decide (hi ≤ 1) &&
    decide (1 / 10 + 1 / 10000 + (B q).ghi * respHi lo < 997 / 1000) &&
    decide (1003 / 1000 ≤ 1 / 10 + (B q).glo * respLo hi) &&
    decide (W0 ≤ (B q).alo + lo) && decide ((B q).ahi + hi ≤ W1)))

/-- The number of pulsed slots that may arrive after `T - 1/20` (they may raise the recovery). -/
def nlOf (B : Batch) (T : ℚ) : ℕ :=
  (if (B 0).on = true ∧ T < (B 0).ahi + 1 / 20 then 1 else 0) +
  (if (B 1).on = true ∧ T < (B 1).ahi + 1 / 20 then 1 else 0) +
  (if (B 2).on = true ∧ T < (B 2).ahi + 1 / 20 then 1 else 0)

theorem nlOf_le (B : Batch) (T : ℚ) : nlOf B T ≤ 3 := by
  unfold nlOf; split_ifs <;> omega

theorem card_late_le {B : Batch} {T : ℚ} {S : Finset Port} (hS : ∀ q, q ∈ S ↔ (B q).on = true)
    {a : Port → ℝ} (ha : ∀ q ∈ S, a q ≤ (B q).ahi) :
    (S.filter (fun p => (T : ℝ) < a p + 1 / 20)).card ≤ nlOf B T := by
  have sub : S.filter (fun p => (T : ℝ) < a p + 1 / 20) ⊆
      Finset.univ.filter (fun q => (B q).on = true ∧ T < (B q).ahi + 1 / 20) := by
    intro q hq
    obtain ⟨hqS, hqT⟩ := Finset.mem_filter.1 hq
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (hS q).1 hqS, ?_⟩
    have := ha q hqS
    have : ((T : ℚ) : ℝ) < (((B q).ahi + 1 / 20 : ℚ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  refine (Finset.card_le_card sub).trans (le_of_eq ?_)
  rw [Finset.card_filter, Fin.sum_univ_three]; rfl

theorem allOn_spec {B : Batch} {c : Slot → Bool} (h : allOn B c = true) (q : Port)
    (hq : (B q).on = true) : c (B q) = true := by
  unfold allOn at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  fin_cases q <;> simp_all

theorem sumOn_eq {B : Batch} {S : Finset Port} (hS : ∀ q, q ∈ S ↔ (B q).on = true)
    (f : Slot → ℚ) : ((sumOn B f : ℚ) : ℝ) = ∑ q ∈ S, ((f (B q) : ℚ) : ℝ) := by
  have : ∑ q ∈ S, ((f (B q) : ℚ) : ℝ) =
      ∑ q : Port, if (B q).on = true then ((f (B q) : ℚ) : ℝ) else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext q; simp [hS q]
  rw [this, Fin.sum_univ_three]; unfold sumOn; push_cast
  split_ifs <;> simp_all

theorem sumIdx_eq {B : Batch} {S : Finset Port} (hS : ∀ q, q ∈ S ↔ (B q).on = true)
    (f : Port → ℚ) : ((sumIdx B f : ℚ) : ℝ) = ∑ q ∈ S, ((f q : ℚ) : ℝ) := by
  have : ∑ q ∈ S, ((f q : ℚ) : ℝ) = ∑ q : Port, if (B q).on = true then ((f q : ℚ) : ℝ) else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext q; simp [hS q]
  rw [this, Fin.sum_univ_three]; unfold sumIdx; push_cast
  split_ifs <;> simp_all

theorem qle {x y : ℚ} (h : x ≤ y) : (x : ℝ) ≤ y := Rat.cast_le.2 h
theorem qlt {x y : ℚ} (h : x < y) : (x : ℝ) < y := Rat.cast_lt.2 h

theorem sum_le_of {S : Finset Port} {f g : Port → ℝ} (h : ∀ q ∈ S, f q ≤ g q) :
    ∑ q ∈ S, f q ≤ ∑ q ∈ S, g q := Finset.sum_le_sum h

/-- **Soundness of the skewed certificate.** -/
theorem skewOK_sound {B : Batch} {p0 : Port} {lead : Bool} {hi T Λ W0 W1 : ℚ} {nl : ℕ}
    (hnl : nlOf B T ≤ nl) (h : skewOK B p0 lead hi T Λ W0 W1 = true) {S : Finset Port} (hS : ∀ q, q ∈ S ↔ (B q).on = true)
    {a gain : Port → ℝ} (ha : ∀ q ∈ S, ((B q).alo : ℝ) ≤ a q ∧ a q ≤ (B q).ahi)
    (hg : ∀ q ∈ S, ((B q).glo : ℝ) ≤ gain q ∧ gain q ≤ (B q).ghi)
    {level score : ℝ} (lv : 997 / 1000 ≤ level ∧ level ≤ 1003 / 1000) {fires : Bool}
    (hf : fires = true) :
    TimingT (Λ : ℝ) (Λ : ℝ) nl level S a W0 W1 score gain fires := by
  unfold skewOK at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp0, hlead⟩, hall⟩, h0⟩, h1⟩, hbelow⟩, habove⟩, hw0⟩, hw1⟩ := h
  have spec : ∀ q ∈ S, T - (B q).alo ≤ 1 ∧ (B p0).ahi + hi < (B q).alo + 6 / 5 ∧
      (B q).ahi ≤ T + Λ ∧ 0 ≤ (B q).glo ∧ (B q).glo ≤ (B q).ghi := by
    intro q hq
    have := allOn_spec hall q ((hS q).1 hq)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := this
    exact ⟨a1, a2, a3, a4, a5⟩
  have hp0S : p0 ∈ S := (hS p0).2 hp0
  have gpos : ∀ q ∈ S, 0 ≤ gain q := fun q hq => by
    have := (spec q hq).2.2.2.1; have := (hg q hq).1
    have : (0 : ℝ) ≤ (B q).glo := by exact_mod_cast (spec q hq).2.2.2.1
    linarith
  have hT1 : ∀ q ∈ S, (T : ℝ) - a q ≤ 1 := by
    intro q hq
    have := (ha q hq).1
    have := qle (spec q hq).1
    push_cast at this
    linarith
  have hBel : 1 / 10 + 1 / 10000 + ∑ q ∈ S, gain q * R (T - a q) < level := by
    have key : ∑ q ∈ S, gain q * R (T - a q) ≤ ∑ q ∈ S, (((B q).ghi * RHi (T - (B q).alo) : ℚ) : ℝ) := by
      apply Finset.sum_le_sum
      intro q hq
      have hT1 : ((T - (B q).alo : ℚ) : ℝ) ≤ 1 := by exact_mod_cast (spec q hq).1
      have r1 : R (T - a q) ≤ R ((T - (B q).alo : ℚ) : ℝ) :=
        R_mono_le_one (by push_cast; linarith [(ha q hq).1]) hT1
      have r2 := R_le_RHi (u := T - (B q).alo) (spec q hq).1
      have r0 := R_nonneg (T - a q)
      have g2 := (hg q hq).2
      have rh0 : (0 : ℝ) ≤ (RHi (T - (B q).alo) : ℝ) := (R_nonneg _).trans r2
      push_cast
      calc gain q * R (T - a q) ≤ gain q * (RHi (T - (B q).alo) : ℝ) :=
            mul_le_mul_of_nonneg_left (r1.trans r2) (gpos q hq)
        _ ≤ ((B q).ghi : ℝ) * (RHi (T - (B q).alo) : ℝ) := mul_le_mul_of_nonneg_right g2 rh0
    have e := sumOn_eq hS (fun c => c.ghi * RHi (T - c.alo))
    have b' := qlt hbelow
    push_cast at b'
    rw [e] at b'
    linarith [lv.1]
  have hAbo : level ≤ 1 / 10 + ∑ q ∈ S, gain q * R (a p0 + hi - a q) := by
    have h0' : (0 : ℝ) ≤ hi := by exact_mod_cast h0
    have h1' : (hi : ℝ) ≤ 1 := by exact_mod_cast h1
    have rl0 : (0 : ℝ) ≤ respLo hi := by exact_mod_cast respLo_nonneg hi
    have term : ∀ q ∈ S, (((if q = p0 then (B q).glo * respLo hi
        else if (B p0).ahi + hi - (B q).alo ≤ 1 then (B q).glo * RLo ((B p0).alo + hi - (B q).ahi)
        else 0) : ℚ) : ℝ) ≤ gain q * R (a p0 + hi - a q) := by
      intro q hq
      have g0 : (0 : ℝ) ≤ (B q).glo := by exact_mod_cast (spec q hq).2.2.2.1
      have gl := (hg q hq).1
      split_ifs with e e'
      · subst e
        rw [show a q + hi - a q = (hi : ℝ) by ring, R_pulse h0' h1']
        push_cast
        exact mul_le_mul gl (respLo_le_response h0 h1) rl0 (gpos q hq)
      · have hu := qle e'
        push_cast at hu
        have hle : (((B p0).alo + hi - (B q).ahi : ℚ) : ℝ) ≤ a p0 + hi - a q := by
          push_cast; linarith [(ha p0 hp0S).1, (ha q hq).2]
        have hup : a p0 + hi - a q ≤ 1 := by linarith [(ha p0 hp0S).2, (ha q hq).1]
        have h3 : (B p0).alo ≤ (B p0).ahi := by
          have := ha p0 hp0S; exact_mod_cast this.1.trans this.2
        have h4 : (B q).alo ≤ (B q).ahi := by
          have := ha q hq; exact_mod_cast this.1.trans this.2
        have r1 := RLo_le_R (u := (B p0).alo + hi - (B q).ahi) (by linarith)
        have r2 := R_mono_le_one hle hup
        have rl0' : (0 : ℝ) ≤ RLo ((B p0).alo + hi - (B q).ahi) := by exact_mod_cast RLo_nonneg _
        push_cast
        exact mul_le_mul gl (r1.trans r2) rl0' (gpos q hq)
      · simp only [Rat.cast_zero]; exact mul_nonneg (gpos q hq) (R_nonneg _)
    have sum : ((aboveSum B p0 hi : ℚ) : ℝ) ≤ ∑ q ∈ S, gain q * R (a p0 + hi - a q) := by
      unfold aboveSum; rw [sumIdx_eq hS]; exact Finset.sum_le_sum term
    have ab := qle habove
    push_cast at ab
    linarith [lv.2]
  have hH1 : ∀ q ∈ S, a p0 + hi < a q + 6 / 5 := by
    intro q hq
    have := (ha p0 hp0S).2; have := (ha q hq).1
    have := qlt (spec q hq).2.1
    push_cast at this
    linarith
  have hH2 : ∀ q ∈ S, a q ≤ T + Λ := by
    intro q hq
    have := (ha q hq).2
    have := qle (spec q hq).2.2.1
    push_cast at this
    linarith
  have hW1 : a p0 + hi ≤ (W1 : ℝ) := by
    have := (ha p0 hp0S).2
    have := qle hw1
    push_cast at this
    linarith
  have h0' : (0 : ℝ) ≤ hi := by exact_mod_cast h0
  have h1' : (hi : ℝ) ≤ 1 := by exact_mod_cast h1
  have hw0' : (W0 : ℝ) ≤ T := by exact_mod_cast hw0
  have hNL := (card_late_le (T := T) hS (fun q hq => (ha q hq).2)).trans hnl
  cases lead with
  | false => exact .skewW p0 hi T hf hp0S hT1 h0' h1' hBel hAbo hH1 hH2 hNL hw0' hW1
  | true =>
    have hLead : ∃ p ∈ S, a p + 1 / 20 ≤ (T : ℝ) := by
      have lead1 : ∀ q, (B q).on = true → (B q).ahi + 1 / 20 ≤ T → ∃ p ∈ S, a p + 1 / 20 ≤ (T : ℝ) :=
        fun q o l => ⟨q, (hS q).2 o, by
          have h1 := (ha q ((hS q).2 o)).2
          have h2 := qle l
          push_cast at h2
          linarith⟩
      rcases hlead with ((hn | ⟨o, l⟩) | ⟨o, l⟩) | ⟨o, l⟩
      · simp at hn
      · exact lead1 0 o l
      · exact lead1 1 o l
      · exact lead1 2 o l
    exact .skew p0 hi T hf hp0S hLead hT1 h0' h1' hBel hAbo hH1 hH2 hNL hw0' hW1

/-- **Soundness of the same-date certificate.** -/
theorem sameOK_sound {B : Batch} {fires : Bool} {t lo hi W0 W1 : ℚ}
    (h : sameOK B fires t lo hi W0 W1 = true) {S : Finset Port}
    (hS : ∀ q, q ∈ S ↔ (B q).on = true) {a gain : Port → ℝ}
    (ha : ∀ q ∈ S, ((B q).alo : ℝ) ≤ a q ∧ a q ≤ (B q).ahi)
    (hg : ∀ q ∈ S, ((B q).glo : ℝ) ≤ gain q ∧ gain q ≤ (B q).ghi)
    {level : ℝ} (lv : 997 / 1000 ≤ level ∧ level ≤ 1003 / 1000) (Λ : ℝ) (nl : ℕ) :
    TimingT Λ Λ nl level S a W0 W1 (∑ q ∈ S, gain q) gain fires := by
  unfold sameOK at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨hall, hfire⟩ := h
  have spec : ∀ q ∈ S, (B q).alo = t ∧ (B q).ahi = t ∧ 0 ≤ (B q).glo ∧ (B q).glo ≤ (B q).ghi := by
    intro q hq
    have := allOn_spec hall q ((hS q).1 hq)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := this
    exact ⟨a1, a2, a3, a4⟩
  have hat : ∀ q ∈ S, a q = t := fun q hq => by
    have := ha q hq; rw [(spec q hq).1, (spec q hq).2.1] at this
    exact le_antisymm this.2 this.1
  refine .same t lo hi hat fun hf => ?_
  rcases hfire with hf' | ⟨⟨⟨⟨⟨⟨⟨l0, l1⟩, h0⟩, h1⟩, hb⟩, hab⟩, w0⟩, w1⟩
  · rw [hf] at hf'; cases hf'
  have sHi : ∑ q ∈ S, gain q ≤ ((sumOn B (fun c => c.ghi) : ℚ) : ℝ) := by
    rw [sumOn_eq hS]; exact Finset.sum_le_sum fun q hq => (hg q hq).2
  have sLo : ((sumOn B (fun c => c.glo) : ℚ) : ℝ) ≤ ∑ q ∈ S, gain q := by
    rw [sumOn_eq hS]; exact Finset.sum_le_sum fun q hq => (hg q hq).1
  have sLo0 : (0 : ℝ) ≤ ((sumOn B (fun c => c.glo) : ℚ) : ℝ) := by
    rw [sumOn_eq hS]; exact Finset.sum_nonneg fun q hq => by exact_mod_cast (spec q hq).2.2.1
  have r0 : 0 ≤ response (lo : ℝ) := response_nonnegative (by exact_mod_cast l0)
  have rh := response_le_respHi l0 l1
  have rl := respLo_le_response h0 h1
  have rl0 : (0 : ℝ) ≤ respLo hi := by
    unfold respLo; split_ifs
    · have := (show (0:ℚ) ≤ _ from sub_nonneg.2 ‹_›)
      have := qle (mul_nonneg (show (0:ℚ) ≤ 15641 / 10000 by norm_num) this)
      push_cast at this ⊢; linarith
    · simp
  have g0 : 0 ≤ ∑ q ∈ S, gain q := sLo0.trans sLo
  refine ⟨by exact_mod_cast l0, by exact_mod_cast l1, by exact_mod_cast h0, by exact_mod_cast h1,
    ?_, ?_, by exact_mod_cast w0, by exact_mod_cast w1⟩
  · have b' := qlt hb
    push_cast at b'
    have rh0 : (0:ℝ) ≤ respHi lo := r0.trans rh
    have : (∑ q ∈ S, gain q) * response lo ≤ ((sumOn B (fun c => c.ghi) : ℚ) : ℝ) * respHi lo :=
      mul_le_mul sHi rh r0 (g0.trans sHi)
    linarith [lv.1]
  · have ab : ((1003 / 1000 : ℚ) : ℝ) ≤ ((1 / 10 + sumOn B (fun c => c.glo) * respLo hi : ℚ) : ℝ) := by
      exact_mod_cast hab
    push_cast at ab
    have : ((sumOn B (fun c => c.glo) : ℚ) : ℝ) * respLo hi ≤ (∑ q ∈ S, gain q) * response hi :=
      mul_le_mul sLo rl rl0 g0
    linarith [lv.2]

/-- **Soundness of the single-slot certificate.** -/
theorem singleOK_sound {B : Batch} {q : Port} {fires : Bool} {lo hi W0 W1 : ℚ}
    (h : singleOK B q fires lo hi W0 W1 = true) {S : Finset Port}
    (hS : ∀ r, r ∈ S ↔ (B r).on = true) {a gain : Port → ℝ}
    (ha : ∀ r ∈ S, ((B r).alo : ℝ) ≤ a r ∧ a r ≤ (B r).ahi)
    (hg : ∀ r ∈ S, ((B r).glo : ℝ) ≤ gain r ∧ gain r ≤ (B r).ghi)
    {level : ℝ} (lv : 997 / 1000 ≤ level ∧ level ≤ 1003 / 1000) (Λ : ℝ) (nl : ℕ) :
    TimingT Λ Λ nl level S a W0 W1 (∑ r ∈ S, gain r) gain fires := by
  unfold singleOK at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hq, -⟩, ⟨⟨o0, o1⟩, o2⟩⟩, g0⟩, g1⟩, hfire⟩ := h
  have only : ∀ r, (B r).on = true → r = q := by
    intro r hr
    fin_cases r
    · rcases o0 with e | e
      · exact ((by simpa using e : q = 0)).symm
      · simp_all
    · rcases o1 with e | e
      · exact ((by simpa using e : q = 1)).symm
      · simp_all
    · rcases o2 with e | e
      · exact ((by simpa using e : q = 2)).symm
      · simp_all
  have Sq : S = {q} := by
    ext r; rw [hS r, Finset.mem_singleton]
    exact ⟨only r, fun e => e ▸ hq⟩
  subst Sq
  have hqS : q ∈ ({q} : Finset Port) := Finset.mem_singleton_self q
  refine .same (a q) lo hi (fun r hr => by rw [Finset.mem_singleton.1 hr]) fun hf => ?_
  rcases hfire with hf' | ⟨⟨⟨⟨⟨⟨⟨l0, l1⟩, h0⟩, h1⟩, hb⟩, hab⟩, w0⟩, w1⟩
  · rw [hf] at hf'; cases hf'
  rw [Finset.sum_singleton]
  have gq := hg q hqS
  have aq := ha q hqS
  have r0 : 0 ≤ response (lo : ℝ) := response_nonnegative (by exact_mod_cast l0)
  have rh := response_le_respHi l0 l1
  have rl := respLo_le_response h0 h1
  have rl0 : (0 : ℝ) ≤ respLo hi := by exact_mod_cast respLo_nonneg hi
  have g0' : (0 : ℝ) ≤ (B q).glo := by exact_mod_cast g0
  refine ⟨by exact_mod_cast l0, by exact_mod_cast l1, by exact_mod_cast h0, by exact_mod_cast h1,
    ?_, ?_, ?_, ?_⟩
  · have b' := qlt hb
    push_cast at b'
    have : gain q * response lo ≤ (B q).ghi * respHi lo :=
      mul_le_mul gq.2 rh r0 (g0'.trans (gq.1.trans gq.2))
    linarith [lv.1]
  · have ab := qle hab
    push_cast at ab
    have : ((B q).glo : ℝ) * respLo hi ≤ gain q * response hi :=
      mul_le_mul gq.1 rl rl0 (g0'.trans gq.1)
    linarith [lv.2]
  · have := qle w0; push_cast at this; linarith [aq.1]
  · have := qle w1; push_cast at this; linarith [aq.2]

end RecursiveLearning.Native.M4.Cert
