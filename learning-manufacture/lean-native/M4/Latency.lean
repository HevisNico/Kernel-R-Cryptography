import Training.NativeCellDesigns

/-! # M4: finite latency certificates

The FIRE date of a rested cell driven by a summed gain `G` is the first contact of the READY
response `readyPulse q G t0` with the realised FIRE level. This file proves

* `readyPulse_strictMonoOn_rest`: from a rest charge (`1/10 ≤ q ≤ 1/10 + 1/10⁴`) and with
  `G ≥ 1/10`, the response is strictly increasing on the whole pulse `[t0, t0 + 1]`;
* `fire_date_window`: a contact date `tf` lies in `(t0 + lo, t0 + hi]` as soon as
  `1/10 + 1/10⁴ + G·h(lo) < level ≤ 1/10 + G·h(hi)`;
* rational enclosures of the unit response `h` at the seven dates the gadget uses, from
  `Real.exp_bound` (twelve Taylor terms) and `log 4 ∈ [1.386294, 1.386295]`;
* the seven latency certificates (`LatLo`, `LatHi`) for the FIRE level box `[0.997, 1.003]`:
  fan-in-2 and fan-in-3 OR cells at `G ≤ 8.024` and `G ≤ 12.036`, the unit cells at one, two and
  three dosed ports, and the single-port upper bounds for an OR port (`G ≥ 3.8883`) and a dosed
  unit port (`G ≥ 2.1726624`). -/

namespace RecursiveLearning.Native.M4
open KernelR.Hybrid Set

theorem a_lo : (1386294 / 1000000 : ℝ) ≤ a := by dsimp [a]; linarith [KernelR.log_four_bounds.1]
theorem a_hi : a ≤ 1386295 / 1000000 := by dsimp [a]; linarith [KernelR.log_four_bounds.2]

theorem ratio_bounds : (15641 / 10000 : ℝ) ≤ a / (a - 1 / 2) ∧ a / (a - 1 / 2) ≤ 15642 / 10000 := by
  have h1 := a_lo; have h2 := a_hi
  have hpos : 0 < a - 1 / 2 := by linarith
  constructor
  · rw [le_div_iff₀ hpos]; linarith
  · rw [div_le_iff₀ hpos]; linarith

theorem exp_le_of {x c : ℝ} (hx : |x| ≤ 1)
    (h : ∑ i ∈ Finset.range 12, x ^ i / (i.factorial : ℝ) +
      |x| ^ 12 * (((12 : ℕ).succ : ℝ) / (((12 : ℕ).factorial : ℝ) * (12 : ℕ))) ≤ c) :
    Real.exp x ≤ c := by
  have := Real.exp_bound hx (n := 12) (by norm_num)
  linarith [(abs_sub_le_iff.mp this).1]

theorem le_exp_of {x c : ℝ} (hx : |x| ≤ 1)
    (h : c ≤ ∑ i ∈ Finset.range 12, x ^ i / (i.factorial : ℝ) -
      |x| ^ 12 * (((12 : ℕ).succ : ℝ) / (((12 : ℕ).factorial : ℝ) * (12 : ℕ)))) :
    c ≤ Real.exp x := by
  have := Real.exp_bound hx (n := 12) (by norm_num)
  linarith [(abs_sub_le_iff.mp this).2]

/-- Upper enclosure of the unit response. -/
theorem resp_le {u e1 e2 : ℝ} (hu : 0 ≤ u) (h1 : Real.exp (-(1 / 2) * u) ≤ e1)
    (h2 : e2 ≤ Real.exp (-(1386295 / 1000000) * u)) :
    response u ≤ 15642 / 10000 * (e1 - e2) := by
  have hr := ratio_bounds
  have ha := a_hi; have ha' := a_lo
  have h2' : e2 ≤ Real.exp (-a * u) :=
    h2.trans (Real.exp_le_exp.2 (by nlinarith))
  have hd : 0 ≤ Real.exp (-(1 / 2) * u) - Real.exp (-a * u) :=
    sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith))
  unfold response
  calc a / (a - 1 / 2) * (Real.exp (-(1 / 2) * u) - Real.exp (-a * u))
      ≤ 15642 / 10000 * (Real.exp (-(1 / 2) * u) - Real.exp (-a * u)) :=
        mul_le_mul_of_nonneg_right hr.2 hd
    _ ≤ 15642 / 10000 * (e1 - e2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num); linarith

/-- Lower enclosure of the unit response. -/
theorem le_resp {u e1 e2 : ℝ} (hu : 0 ≤ u) (h1 : e1 ≤ Real.exp (-(1 / 2) * u))
    (h2 : Real.exp (-(1386294 / 1000000) * u) ≤ e2) (h12 : e2 ≤ e1) :
    15641 / 10000 * (e1 - e2) ≤ response u := by
  have hr := ratio_bounds
  have ha := a_hi; have ha' := a_lo
  have h2' : Real.exp (-a * u) ≤ e2 :=
    (Real.exp_le_exp.2 (by nlinarith)).trans h2
  unfold response
  calc 15641 / 10000 * (e1 - e2)
      ≤ 15641 / 10000 * (Real.exp (-(1 / 2) * u) - Real.exp (-a * u)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num); linarith
    _ ≤ a / (a - 1 / 2) * (Real.exp (-(1 / 2) * u) - Real.exp (-a * u)) :=
        mul_le_mul_of_nonneg_right hr.1 (by linarith)

/-! ## Monotone response and the FIRE date -/

/-- The slope of the unit response is at least `1/40` on the pulse. -/
theorem response_slope {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    1 / 40 ≤ a * Real.exp (-a * v) - 1 / 2 * response v := by
  have alo : (69 / 50 : ℝ) ≤ a := by linarith [a_lo]
  have tail : (1 / 4 : ℝ) ≤ Real.exp (-a * v) := by
    rw [← exp_neg_a]
    exact Real.exp_le_exp.mpr
      (by nlinarith [mul_nonneg (show 0 ≤ a by linarith) (sub_nonneg.mpr h1)])
  have := response_uniform_upper h0
  nlinarith [mul_le_mul alo tail (by norm_num) (by linarith : 0 ≤ a)]

/-- From a rest charge, the READY response to a summed gain `G ≥ 1/10` rises on the pulse. -/
theorem readyPulse_strictMonoOn_rest {q G t0 : ℝ} (hq : 1 / 10 ≤ q ∧ q ≤ 1 / 10 + 1 / 10000)
    (hG : 1 / 10 ≤ G) : StrictMonoOn (readyPulse q G t0) (Icc t0 (t0 + 1)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t _ => (readyPulse_derivative q G t0 t).continuousAt.continuousWithinAt)
  intro t ht
  have hcc := interior_subset ht
  have hd : 0 ≤ t - t0 := sub_nonneg.mpr hcc.1
  have hdu : t - t0 ≤ 1 := by linarith [hcc.2]
  rw [(readyPulse_derivative q G t0 t).deriv]
  have sl := response_slope hd hdu
  have he : Real.exp (-(1 / 2) * (t - t0)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hp : 0 ≤ Real.exp (-(1 / 2) * (t - t0)) := (Real.exp_pos _).le
  have carry : (q - 1 / 10) * Real.exp (-(1 / 2) * (t - t0)) ≤ 1 / 10000 := by
    nlinarith
  have hs := mul_le_mul_of_nonneg_left sl (show 0 ≤ G by linarith)
  dsimp [readyPulse]
  nlinarith

/-- **The FIRE date window.** A contact of the READY response with the level on the pulse lies
in `(t0 + lo, t0 + hi]` under the two latency inequalities. -/
theorem fire_date_window {q G level t0 tf lo hi : ℝ} (hq : 1 / 10 ≤ q ∧ q ≤ 1 / 10 + 1 / 10000)
    (hG : 1 / 10 ≤ G) (htf : tf ∈ Icc t0 (t0 + 1)) (heq : readyPulse q G t0 tf = level)
    (hlo0 : 0 ≤ lo) (hlo1 : lo ≤ 1) (hhi0 : 0 ≤ hi) (hhi1 : hi ≤ 1)
    (below : 1 / 10 + 1 / 10000 + G * response lo < level)
    (above : level ≤ 1 / 10 + G * response hi) :
    t0 + lo < tf ∧ tf ≤ t0 + hi := by
  constructor
  · by_contra hle
    replace hle : tf ≤ t0 + lo := le_of_not_gt hle
    have hm : response (tf - t0) ≤ response lo :=
      response_strictMono_pulse.monotoneOn ⟨by linarith [htf.1], by linarith⟩
        ⟨hlo0, hlo1⟩ (by linarith)
    have he : Real.exp (-(1 / 2) * (tf - t0)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [htf.1])
    have hp : 0 ≤ Real.exp (-(1 / 2) * (tf - t0)) := (Real.exp_pos _).le
    have carry : (q - 1 / 10) * Real.exp (-(1 / 2) * (tf - t0)) ≤ 1 / 10000 := by nlinarith
    have hgm := mul_le_mul_of_nonneg_left hm (show 0 ≤ G by linarith)
    have : readyPulse q G t0 tf < level := by
      dsimp [readyPulse]; linarith
    linarith
  · by_contra hlt
    replace hlt : t0 + hi < tf := lt_of_not_ge hlt
    have mono := readyPulse_strictMonoOn_rest (t0 := t0) hq hG
    have h1 : readyPulse q G t0 (t0 + hi) < readyPulse q G t0 tf :=
      mono ⟨by linarith, by linarith⟩ htf hlt
    have hp : 0 ≤ (q - 1 / 10) * Real.exp (-(1 / 2) * (t0 + hi - t0)) :=
      mul_nonneg (by linarith) (Real.exp_pos _).le
    have : level ≤ readyPulse q G t0 (t0 + hi) := by
      dsimp [readyPulse]; rw [show t0 + hi - t0 = hi by ring] at hp ⊢; linarith
    linarith

/-! ## Response enclosures at the gadget's dates -/


set_option maxHeartbeats 1000000 in
theorem resp_up_or2 : response (43 / 500) ≤ 15642 / 10000 * ((957911391 / 1000000000) - (110951411 / 125000000)) :=
  resp_le (by norm_num)
    (exp_le_of (x := -(1 / 2) * (43 / 500)) (by norm_num [abs_of_nonpos])
      (by norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_nonpos]))
    (le_exp_of (x := -(1386295 / 1000000) * (43 / 500)) (by norm_num [abs_of_nonpos])
      (by norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_nonpos]))

/-- Latency lower certificate: a drive `G ≤ 8.024` stays below every level `≥ 0.997` until
`0.086` after the batch. -/
theorem latLo_or2 {G level : ℝ} (hG : G ≤ (1003 / 125)) (hl : 997 / 1000 ≤ level) :
    1 / 10 + 1 / 10000 + G * response (43 / 500) < level := by
  have r := resp_up_or2
  have r0 : 0 ≤ response (43 / 500) := response_nonnegative (by norm_num)
  have := mul_le_mul hG r r0 (by norm_num)
  nlinarith

set_option maxHeartbeats 1000000 in
theorem resp_up_or3 : response (11 / 200) ≤ 15642 / 10000 * ((972874683 / 1000000000) - (926588029 / 1000000000)) :=
  resp_le (by norm_num)
    (exp_le_of (x := -(1 / 2) * (11 / 200)) (by norm_num [abs_of_nonpos])
      (by norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_nonpos]))
    (le_exp_of (x := -(1386295 / 1000000) * (11 / 200)) (by norm_num [abs_of_nonpos])
      (by norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_nonpos]))

/-- Latency lower certificate: a drive `G ≤ 12.036` stays below every level `≥ 0.997` until
`0.055` after the batch. -/
theorem latLo_or3 {G level : ℝ} (hG : G ≤ (3009 / 250)) (hl : 997 / 1000 ≤ level) :
    1 / 10 + 1 / 10000 + G * response (11 / 200) < level := by
  have r := resp_up_or3
  have r0 : 0 ≤ response (11 / 200) := response_nonnegative (by norm_num)
  have := mul_le_mul hG r r0 (by norm_num)
  nlinarith

set_option maxHeartbeats 1000000 in
theorem resp_up_u1 : response (443 / 1000) ≤ 15642 / 10000 * ((801315923 / 1000000000) - (541112169 / 1000000000)) :=
  resp_le (by norm_num)
    (exp_le_of (x := -(1 / 2) * (443 / 1000)) (by norm_num [abs_of_nonpos])
      (by norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_nonpos]))
    (le_exp_of (x := -(1386295 / 1000000) * (443 / 1000)) (by norm_num [abs_of_nonpos])
      (by norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_nonpos]))

/-- Latency lower certificate: a drive `G ≤ 2.2001808` stays below every level `≥ 0.997` until
`0.443` after the batch. -/
theorem latLo_u1 {G level : ℝ} (hG : G ≤ (1375113 / 625000)) (hl : 997 / 1000 ≤ level) :
    1 / 10 + 1 / 10000 + G * response (443 / 1000) < level := by
  have r := resp_up_u1
  have r0 : 0 ≤ response (443 / 1000) := response_nonnegative (by norm_num)
  have := mul_le_mul hG r r0 (by norm_num)
  nlinarith

set_option maxHeartbeats 1000000 in
theorem resp_up_u2 : response (171 / 1000) ≤ 15642 / 10000 * ((114756643 / 125000000) - (394473377 / 500000000)) :=
  resp_le (by norm_num)
    (exp_le_of (x := -(1 / 2) * (171 / 1000)) (by norm_num [abs_of_nonpos])
      (by norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_nonpos]))
    (le_exp_of (x := -(1386295 / 1000000) * (171 / 1000)) (by norm_num [abs_of_nonpos])
      (by norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_nonpos]))

/-- Latency lower certificate: a drive `G ≤ 4.4003616` stays below every level `≥ 0.997` until
`0.171` after the batch. -/
theorem latLo_u2 {G level : ℝ} (hG : G ≤ (1375113 / 312500)) (hl : 997 / 1000 ≤ level) :
    1 / 10 + 1 / 10000 + G * response (171 / 1000) < level := by
  have r := resp_up_u2
  have r0 : 0 ≤ response (171 / 1000) := response_nonnegative (by norm_num)
  have := mul_le_mul hG r r0 (by norm_num)
  nlinarith

set_option maxHeartbeats 1000000 in
theorem resp_up_u3 : response (107 / 1000) ≤ 15642 / 10000 * ((473952971 / 500000000) - (431071743 / 500000000)) :=
  resp_le (by norm_num)
    (exp_le_of (x := -(1 / 2) * (107 / 1000)) (by norm_num [abs_of_nonpos])
      (by norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_nonpos]))
    (le_exp_of (x := -(1386295 / 1000000) * (107 / 1000)) (by norm_num [abs_of_nonpos])
      (by norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_nonpos]))

/-- Latency lower certificate: a drive `G ≤ 6.6005424` stays below every level `≥ 0.997` until
`0.107` after the batch. -/
theorem latLo_u3 {G level : ℝ} (hG : G ≤ (4125339 / 625000)) (hl : 997 / 1000 ≤ level) :
    1 / 10 + 1 / 10000 + G * response (107 / 1000) < level := by
  have r := resp_up_u3
  have r0 : 0 ≤ response (107 / 1000) := response_nonnegative (by norm_num)
  have := mul_le_mul hG r r0 (by norm_num)
  nlinarith

set_option maxHeartbeats 1000000 in
theorem resp_dn_or1 : 15641 / 10000 * ((903029551 / 1000000000) - (753667511 / 1000000000)) ≤ response (51 / 250) :=
  le_resp (by norm_num)
    (le_exp_of (x := -(1 / 2) * (51 / 250)) (by norm_num [abs_of_nonpos])
      (by norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_nonpos]))
    (exp_le_of (x := -(1386294 / 1000000) * (51 / 250)) (by norm_num [abs_of_nonpos])
      (by norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_nonpos]))
    (by norm_num)

/-- Latency upper certificate: a single port of gain `≥ 3.8883` reaches every level `≤ 1.003`
within `0.204` of its arrival. -/
theorem latHi_or1 {G level : ℝ} (hG : (38883 / 10000) ≤ G) (hl : level ≤ 1003 / 1000) :
    level ≤ 1 / 10 + G * response (51 / 250) := by
  have r := resp_dn_or1
  have := mul_le_mul hG r (by norm_num) (by linarith)
  nlinarith

set_option maxHeartbeats 1000000 in
theorem resp_dn_u1 : 15641 / 10000 * ((158827287 / 200000000) - (527776947 / 1000000000)) ≤ response (461 / 1000) :=
  le_resp (by norm_num)
    (le_exp_of (x := -(1 / 2) * (461 / 1000)) (by norm_num [abs_of_nonpos])
      (by norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_nonpos]))
    (exp_le_of (x := -(1386294 / 1000000) * (461 / 1000)) (by norm_num [abs_of_nonpos])
      (by norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_nonpos]))
    (by norm_num)

/-- Latency upper certificate: a single port of gain `≥ 2.1726624` reaches every level `≤ 1.003`
within `0.461` of its arrival. -/
theorem latHi_u1 {G level : ℝ} (hG : (678957 / 312500) ≤ G) (hl : level ≤ 1003 / 1000) :
    level ≤ 1 / 10 + G * response (461 / 1000) := by
  have r := resp_dn_u1
  have := mul_le_mul hG r (by norm_num) (by linarith)
  nlinarith

end RecursiveLearning.Native.M4
