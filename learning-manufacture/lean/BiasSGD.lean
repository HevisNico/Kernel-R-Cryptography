import Pegasos

/-! # C2b (2): minibatch hinge SGD with a bias term

Each example also activates a bias input of value `c ≥ 0`; the model has weights `w` and a bias
weight `β`. One minibatch step (learning rate `η`, batch size `b`, mean reduction, features of value
`a`, no regularisation), all examples read at the same `(w, β)`:

  `(w, β) ← (w, β) + (η/b) · ∑_{(T, y) ∈ B, y(⟨w, x⟩ + cβ) < 1} y·(a·1_T, c)`.

The bias couples all examples: every update raises `β`, which can stop later examples from
updating. When the bias input is small (`(η/b)·c²·|W| < 1`) this never happens on the hard
instances, and the counting argument goes through.

* `hinge_bias_uniform_iff_exactCover`: if every example has `s ≥ 1` active features, `b·s` divides
  `|W|` and `q·s = |W|`, the weights `((η/b)·a·1_W, (η/b)·c·q)` are feasible iff the dataset contains
  an exact cover of `W`. Exact feasibility stays NP-complete with a bias term.
-/

namespace D1

variable {α : Type*} [DecidableEq α]

/-- Violators of a batch at `(w, β)` (labels `true` = +1). -/
def bviolL (a c : ℚ) (st : (α → ℚ) × ℚ) (B : Multiset (Finset α × Bool)) :
    Multiset (Finset α × Bool) :=
  B.filter fun e => (if e.2 then (1 : ℚ) else -1) * (a * ∑ i ∈ e.1, st.1 i + c * st.2) < 1

/-- One minibatch step with a bias input. -/
def hbbstep (η a c : ℚ) (b : ℕ) (st : (α → ℚ) × ℚ) (B : Multiset (Finset α × Bool)) :
    (α → ℚ) × ℚ :=
  (fun p => st.1 p + (η / b) *
      ((bviolL a c st B).map fun e => if p ∈ e.1 then (if e.2 then a else -a) else 0).sum,
    st.2 + (η / b) * ((bviolL a c st B).map fun e => if e.2 then c else -c).sum)

def hbbrun (η a c : ℚ) (b : ℕ) : (α → ℚ) × ℚ → List (Multiset (Finset α × Bool)) → (α → ℚ) × ℚ
  | st, [] => st
  | st, B :: bs => hbbrun η a c b (hbbstep η a c b st B) bs

/-- Violators of a positive batch. -/
def bviol (a c : ℚ) (st : (α → ℚ) × ℚ) (B : Multiset (Finset α)) : Multiset (Finset α) :=
  B.filter fun T => a * ∑ i ∈ T, st.1 i + c * st.2 < 1

/-- All violators of a run on positive batches. -/
def hbbwrit (η a c : ℚ) (b : ℕ) : (α → ℚ) × ℚ → List (Multiset (Finset α)) → Multiset (Finset α)
  | _, [] => 0
  | st, B :: bs => bviol a c st B + hbbwrit η a c b (hbbstep η a c b st (posB B)) bs

omit [DecidableEq α] in
theorem sum_map_const_c (c : ℚ) : ∀ (s : Multiset (Finset α)),
    (s.map fun _ => c).sum = c * (Multiset.card s : ℚ) := by
  intro s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons T s ih => rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.card_cons]; push_cast; ring

theorem hbbstep_pos (η a c : ℚ) (b : ℕ) (st : (α → ℚ) × ℚ) (B : Multiset (Finset α)) :
    hbbstep η a c b st (posB B) =
      (fun p => st.1 p + (η / b) * (a * (cnt (bviol a c st B) p : ℚ)),
        st.2 + (η / b) * (c * (Multiset.card (bviol a c st B) : ℚ))) := by
  have hf : bviolL a c st (posB B) = (bviol a c st B).map fun T => (T, true) := by
    unfold bviolL posB bviol
    rw [Multiset.filter_map]
    congr 1
    apply Multiset.filter_congr; intro T _; simp
  unfold hbbstep
  rw [hf]
  simp only [Multiset.map_map, Function.comp_def, ite_true, sum_map_ite_mem a, sum_map_const_c c]
  rfl

theorem mem_of_mem_hbbwrit (η a c : ℚ) (b : ℕ) : ∀ (st : (α → ℚ) × ℚ)
    (bs : List (Multiset (Finset α))) (T : Finset α), T ∈ hbbwrit η a c b st bs → ∃ B ∈ bs, T ∈ B
  | _, [], T, h => by simp [hbbwrit] at h
  | st, B :: bs, T, h => by
    rw [hbbwrit, Multiset.mem_add] at h
    rcases h with h | h
    · exact ⟨B, List.mem_cons_self .., Multiset.mem_of_mem_filter h⟩
    · obtain ⟨B', hB', hT⟩ := mem_of_mem_hbbwrit η a c b _ bs T h
      exact ⟨B', List.mem_cons_of_mem _ hB', hT⟩

/-- Along any run on positive batches, `(w, β) = (η/b)·(a·cnt(updates), c·#updates)`. -/
theorem bias_invariant (η a c : ℚ) (b : ℕ) : ∀ (bs : List (Multiset (Finset α)))
    (Wr : Multiset (Finset α)),
    hbbrun η a c b ((fun p => (η / b) * (a * (cnt Wr p : ℚ))),
        (η / b) * (c * (Multiset.card Wr : ℚ))) (bs.map posB) =
      ((fun p => (η / b) * (a * (cnt (Wr + hbbwrit η a c b ((fun p => (η / b) * (a * (cnt Wr p : ℚ))),
          (η / b) * (c * (Multiset.card Wr : ℚ))) bs) p : ℚ))),
        (η / b) * (c * (Multiset.card (Wr + hbbwrit η a c b ((fun p => (η / b) * (a * (cnt Wr p : ℚ))),
          (η / b) * (c * (Multiset.card Wr : ℚ))) bs) : ℚ)))
  | [], Wr => by simp [hbbrun, hbbwrit]
  | B :: bs, Wr => by
    rw [List.map_cons, hbbrun, hbbwrit, hbbstep_pos]
    set V := bviol a c ((fun p => (η / b) * (a * (cnt Wr p : ℚ))),
      (η / b) * (c * (Multiset.card Wr : ℚ))) B
    have hst : ((fun p => (η / b) * (a * (cnt Wr p : ℚ)) + (η / b) * (a * (cnt V p : ℚ))),
        (η / b) * (c * (Multiset.card Wr : ℚ)) + (η / b) * (c * (Multiset.card V : ℚ))) =
        ((fun p => (η / b) * (a * (cnt (Wr + V) p : ℚ))),
          (η / b) * (c * (Multiset.card (Wr + V) : ℚ))) := by
      refine Prod.ext (funext fun p => ?_) ?_
      · simp only [cnt_add]; push_cast; ring
      · simp only [Multiset.card_add]; push_cast; ring
    simp only at hst ⊢
    rw [hst, bias_invariant η a c b bs (Wr + V), add_assoc]

/-- Batches whose examples put at most one dose per port all update when `(η/b)·c²` times the
number of updates stays below 1. -/
theorem hbbwrit_of_batches {η a c : ℚ} {b : ℕ} (hη : 0 < η) (hb : 1 ≤ b) (hc : 0 ≤ c) :
    ∀ (bs : List (Multiset (Finset α))) (Wr : Multiset (Finset α)),
      (∀ p, cnt (Wr + bs.sum) p ≤ 1) →
      (η / b) * c * c * (Multiset.card (Wr + bs.sum) : ℚ) < 1 →
      hbbwrit η a c b ((fun p => (η / b) * (a * (cnt Wr p : ℚ))),
        (η / b) * (c * (Multiset.card Wr : ℚ))) bs = bs.sum
  | [], _, _, _ => rfl
  | B :: bs, Wr, h, hsmall => by
    have hbq : (0 : ℚ) < b := by exact_mod_cast hb
    have hv : bviol a c ((fun p => (η / b) * (a * (cnt Wr p : ℚ))),
        (η / b) * (c * (Multiset.card Wr : ℚ))) B = B := by
      unfold bviol
      rw [Multiset.filter_eq_self]
      intro T hT
      have h0 : ∑ i ∈ T, (η / b) * (a * (cnt Wr i : ℚ)) = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        have h1 := h p
        have h2 : 1 ≤ cnt B p := by
          have := count_le_cnt (S := B) hp
          have := Multiset.count_pos.2 hT
          omega
        rw [List.sum_cons, ← add_assoc, cnt_add, cnt_add] at h1
        have : cnt Wr p = 0 := by omega
        rw [this]; simp
      simp only
      rw [h0, mul_zero, zero_add]
      have hle : (Multiset.card Wr : ℚ) ≤ Multiset.card (Wr + (B :: bs).sum) := by
        exact_mod_cast Multiset.card_le_card (Multiset.le_add_right _ _)
      have hnn : 0 ≤ η / b * c * c := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hle hnn]
    rw [hbbwrit, hbbstep_pos, hv, List.sum_cons]
    congr 1
    have hst : ((fun p => (η / b) * (a * (cnt Wr p : ℚ)) + (η / b) * (a * (cnt B p : ℚ))),
        (η / b) * (c * (Multiset.card Wr : ℚ)) + (η / b) * (c * (Multiset.card B : ℚ))) =
        ((fun p => (η / b) * (a * (cnt (Wr + B) p : ℚ))),
          (η / b) * (c * (Multiset.card (Wr + B) : ℚ))) := by
      refine Prod.ext (funext fun p => ?_) ?_
      · simp only [cnt_add]; push_cast; ring
      · simp only [Multiset.card_add]; push_cast; ring
    simp only at hst ⊢
    rw [hst]
    apply hbbwrit_of_batches hη hb hc bs (Wr + B)
    · intro p; have := h p; rwa [List.sum_cons, ← add_assoc] at this
    · rwa [List.sum_cons, ← add_assoc] at hsmall

/-- **Main theorem.** With a bias input of small value, feasibility of the weights
`((η/b)·a·1_W, (η/b)·c·q)` by minibatch hinge SGD is exact cover (uniform example size). -/
theorem hinge_bias_uniform_iff_exactCover {η a c : ℚ} {b s q : ℕ} (hη : 0 < η) (ha : 0 < a)
    (hc : 0 ≤ c) (hb : 1 ≤ b) (hs1 : 1 ≤ s) {c0 : Multiset (Finset α)} {W : Finset α}
    (hs : ∀ T ∈ c0, T.card = s) (hdiv : b * s ∣ W.card) (hq : q * s = W.card)
    (hsmall : (η / b) * c * c * W.card < 1) :
    (∃ bs : List (Multiset (Finset α)), (∀ B ∈ bs, B ≤ c0 ∧ Multiset.card B = b) ∧
      hbbrun η a c b (0, 0) (bs.map posB) =
        ((fun p => (η / b) * (a * ((ind W p : ℕ) : ℚ))), (η / b) * (c * (q : ℚ)))) ↔
      ∃ S ≤ c0, cnt S = ind W := by
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  have h00 : ((0 : α → ℚ), (0 : ℚ)) = ((fun p => (η / b) * (a * (cnt (0 : Multiset (Finset α)) p : ℚ))),
      (η / b) * (c * (Multiset.card (0 : Multiset (Finset α)) : ℚ))) := by
    refine Prod.ext (funext fun p => ?_) ?_ <;> simp [cnt]
  constructor
  · rintro ⟨bs, hbs, hr⟩
    rw [h00, bias_invariant η a c b bs 0] at hr
    have h1 := congrArg Prod.fst hr
    simp only [zero_add] at h1
    set Wr := hbbwrit η a c b ((fun p => (η / b) * (a * (cnt (0 : Multiset (Finset α)) p : ℚ))),
        (η / b) * (c * (Multiset.card (0 : Multiset (Finset α)) : ℚ))) bs with hWr
    have hcnt : cnt Wr = ind W := by
      funext p
      have := congrFun h1 p
      have hne : (η / b) * a ≠ 0 := by positivity
      have h2 : ((η / b) * a) * (cnt Wr p : ℚ) = ((η / b) * a) * (ind W p : ℚ) := by
        rw [mul_assoc, mul_assoc]; exact this
      exact_mod_cast mul_left_cancel₀ hne h2
    refine cover_of_writers (fun T hT => ?_) hcnt
    obtain ⟨B, hB, hTB⟩ := mem_of_mem_hbbwrit η a c b _ bs T hT
    exact Multiset.mem_of_le (hbs B hB).1 hTB
  · rintro ⟨S, hSc, hS⟩
    have hcardS : Multiset.card S = q := by
      have h4 : ∀ M : Multiset (Finset α), (∀ U ∈ M, U.card = s) →
          (M.map fun U => U.card).sum = Multiset.card M * s := by
        intro M hM
        induction M using Multiset.induction_on with
        | empty => simp
        | cons U M ih =>
          rw [Multiset.map_cons, Multiset.sum_cons, ih fun V hV => hM V (Multiset.mem_cons_of_mem hV),
            hM U (Multiset.mem_cons_self _ _), Multiset.card_cons]
          ring
      have := h4 S fun U hU => hs U (Multiset.mem_of_le hSc hU)
      rw [cover_card hS, ← hq] at this
      exact (Nat.eq_of_mul_eq_mul_right (by omega) this).symm
    have hbS : b ∣ Multiset.card S := by
      have : b * s ∣ Multiset.card S * s := by rw [hcardS, hq]; exact hdiv
      exact Nat.dvd_of_mul_dvd_mul_right (by omega) this
    obtain ⟨k, hk⟩ := hbS
    obtain ⟨bs, hbs, hsum⟩ := exists_chunks (b := b) k S.toList (by
      rw [Multiset.length_toList, hk, mul_comm])
    rw [Multiset.coe_toList] at hbs hsum
    refine ⟨bs, fun B hB => ⟨(hbs B hB).2.trans hSc, (hbs B hB).1⟩, ?_⟩
    have hqW : (q : ℚ) ≤ W.card := by
      have : q ≤ W.card := by rw [← hq]; exact Nat.le_mul_of_pos_right q (by omega)
      exact_mod_cast this
    have hw := hbbwrit_of_batches (a := a) hη hb hc bs 0 (by
        intro p; rw [zero_add, hsum, hS]; unfold ind; split_ifs <;> omega) (by
        rw [zero_add, hsum, hcardS]
        have hnn : 0 ≤ η / b * c * c := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hqW hnn])
    rw [h00, bias_invariant η a c b bs 0, hw, zero_add, hsum, hS, hcardS]

end D1
