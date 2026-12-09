import Perceptron
import OrderHamilton
import Mathlib.Data.Rat.Floor

/-! # C1: SGD on the hinge loss is the guarded learner

A linear model trained by SGD on the hinge loss `max(0, 1 − y⟨w, x⟩)`, batch size 1, constant
learning rate `η > 0`, binary features (an example is the set of its active features) and labels
`y = ±1`, no bias and no regularisation. At the kink the subgradient is taken to be 0. One step is

  if `y⟨w, x⟩ < 1` then `w ← w + η y x`, else `w` is unchanged.

The flat part of the hinge loss is the silence guard: a correctly classified example with margin
has zero gradient and writes nothing. On positive examples every update is a whole dose `η` on each
active feature, so the weights are `η` times the state of the guarded learner, with threshold
`t = ⌈1/η⌉` (`hrun_positive`). Everything proved for that learner transfers to this SGD:

* `hinge_deniable_witness_iff_exactCover` (`η = 1`): deciding whether the weights could have been
  trained without a given example is NP-complete, even when an honest history is handed over;
* `hinge_twoPort_iff_hamPath` (`η = 1/2`, two active features per example): deciding whether some
  order of the training set produces given weights is NP-complete (Hamiltonian path);
* `hinge_anySequence_iff_exactCover` (`η = 1`): the same holds for the feasibility notion of
  Thudi et al. (USENIX Security 2022), where any sequence of examples, with repetitions, may be used.

Data with negative examples contain these instances. Not covered: minibatches, regularisation
(weight decay), smooth losses.
-/

namespace D1

variable {α : Type*} [DecidableEq α]

/-- One SGD step on the hinge loss (batch size 1, learning rate `η`, label `true` = +1). -/
def hstep (η : ℚ) (w : α → ℚ) (e : Finset α × Bool) : α → ℚ :=
  if (if e.2 then (1 : ℚ) else -1) * ∑ i ∈ e.1, w i < 1 then
    fun i => if i ∈ e.1 then w i + η * (if e.2 then (1 : ℚ) else -1) else w i
  else w

/-- SGD over a list of examples. -/
def hrun (η : ℚ) : (α → ℚ) → List (Finset α × Bool) → (α → ℚ)
  | w, [] => w
  | w, e :: h => hrun η (hstep η w e) h

omit [DecidableEq α] in
theorem scaled_sum (η : ℚ) (g : α → ℕ) (T : Finset α) :
    ∑ i ∈ T, η * (g i : ℚ) = η * ((load g T : ℕ) : ℚ) := by
  unfold load; rw [Nat.cast_sum, Finset.mul_sum]

omit [DecidableEq α] in
/-- The hinge condition is the guard with threshold `⌈1/η⌉`. -/
theorem margin_iff {η : ℚ} (hη : 0 < η) (L : ℕ) : η * (L : ℚ) < 1 ↔ L < ⌈1 / η⌉₊ := by
  rw [Nat.lt_ceil, lt_div_iff₀ hη, mul_comm]

/-- **The bridge.** On positive examples, SGD weights = `η` × guarded state, threshold `⌈1/η⌉`. -/
theorem hrun_positive {η : ℚ} (hη : 0 < η) {C : ℕ} (htC : ⌈1 / η⌉₊ ≤ C) :
    ∀ (A : Multiset (Finset α)) (h : List (Finset α)),
      hrun η (fun p => η * (cnt A p : ℚ)) (pos h) =
        fun p => η * ((run ⌈1 / η⌉₊ C (cnt A) h).1 p : ℚ)
  | A, [] => rfl
  | A, T :: h => by
    simp only [pos, List.map_cons] at *
    rw [hrun]
    have hcond : (if (T, true).2 then (1 : ℚ) else -1) * ∑ i ∈ (T, true).1, η * (cnt A i : ℚ) < 1
        ↔ load (cnt A) T < ⌈1 / η⌉₊ := by
      simp only [ite_true, one_mul]
      rw [scaled_sum]; exact margin_iff hη _
    by_cases hP : Passes ⌈1 / η⌉₊ C (cnt A) T
    · have hw : hstep η (fun p => η * (cnt A p : ℚ)) (T, true) =
          fun p => η * (cnt (T ::ₘ A) p : ℚ) := by
        unfold hstep
        rw [ite_eq_left (hcond.2 hP.1)]
        funext i; rw [cnt_cons]
        by_cases hi : i ∈ T
        · simp only [hi, ite_true, mul_one]; push_cast; ring
        · simp [hi]
      rw [hw, run, ite_eq_left hP, write_cnt htC hP]
      exact hrun_positive hη htC (T ::ₘ A) h
    · have hw : hstep η (fun p => η * (cnt A p : ℚ)) (T, true) = fun p => η * (cnt A p : ℚ) := by
        unfold hstep
        by_cases hs : load (cnt A) T < ⌈1 / η⌉₊
        · have hT : T = ∅ := by
            by_contra hne
            obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.2 hne
            apply hP
            refine ⟨hs, p, hp, ?_⟩
            have := le_load (g := cnt A) hp
            omega
          subst hT
          funext i; simp
        · rw [ite_eq_right (fun h => hs (hcond.1 h))]
      rw [hw, run, ite_eq_right hP]
      exact hrun_positive hη htC A h

theorem hrun_positive_zero {η : ℚ} (hη : 0 < η) {C : ℕ} (htC : ⌈1 / η⌉₊ ≤ C)
    (h : List (Finset α)) :
    hrun η 0 (pos h) = fun p => η * ((run ⌈1 / η⌉₊ C 0 h).1 p : ℚ) := by
  have := hrun_positive hη htC 0 h
  have h0 : (fun p => η * ((cnt (0 : Multiset (Finset α)) p : ℕ) : ℚ)) = 0 := by
    funext p; simp [cnt_zero]
  rw [h0, cnt_zero] at this
  exact this

omit [DecidableEq α] in
/-- If two guarded states give the same SGD weights, they are equal. -/
theorem state_of_weights {η : ℚ} (hη : 0 < η) {g g' : α → ℕ}
    (h : (fun p => η * (g p : ℚ)) = fun p => η * (g' p : ℚ)) : g = g' := by
  funext p
  have := congrFun h p
  have := mul_left_cancel₀ (ne_of_gt hη) this
  exact_mod_cast this

/-- SGD from zero reaches the weights `η · g` by some order of `c` iff `g` is lived. -/
theorem hinge_reach_iff {η : ℚ} (hη : 0 < η) {C : ℕ} (htC : ⌈1 / η⌉₊ ≤ C)
    (c : Multiset (Finset α)) (g : α → ℕ) :
    (∃ h : List (Finset α), (h : Multiset (Finset α)) = c ∧
      hrun η 0 (pos h) = fun p => η * (g p : ℚ)) ↔ ∃ S, Lived ⌈1 / η⌉₊ C c g S := by
  constructor
  · rintro ⟨h, hh, hw⟩
    rw [hrun_positive_zero hη htC] at hw
    exact ⟨(run ⌈1 / η⌉₊ C 0 h).2, h, hh, by rw [← state_of_weights hη hw]⟩
  · rintro ⟨S, h, hh, hr⟩
    exact ⟨h, hh, by rw [hrun_positive_zero hη htC, hr]⟩

/-- **Deniability for hinge SGD (η = 1).** The weights `ind W` are trained from the examples `c0`
(the training set without the witness `W`) iff `c0` contains an exact cover of `W`; the full
training set reaches them honestly. -/
theorem hinge_deniable_witness_iff_exactCover {c0 : Multiset (Finset α)} {W : Finset α}
    (hsub : ∀ T ∈ c0, T ⊆ W ∧ T.Nonempty) (hW : W.Nonempty) :
    (∃ h : List (Finset α), (h : Multiset (Finset α)) = W ::ₘ c0 ∧
        hrun 1 0 (pos h) = fun p => ((ind W p : ℕ) : ℚ)) ∧
      ((∃ h : List (Finset α), (h : Multiset (Finset α)) = c0 ∧
        hrun 1 0 (pos h) = fun p => ((ind W p : ℕ) : ℚ)) ↔ ∃ S ≤ c0, cnt S = ind W) := by
  have ht : ⌈(1 : ℚ) / 1⌉₊ = 1 := by norm_num
  have hC : ⌈(1 : ℚ) / 1⌉₊ ≤ 1 := by rw [ht]
  have key := fun c => hinge_reach_iff (α := α) one_pos hC c (ind W)
  simp only [one_mul] at key
  rw [ht] at key
  refine ⟨(key _).2 ⟨_, witness_lived (le_refl 1) hsub hW⟩, ?_⟩
  rw [key c0, ← deniable_witness_iff_exactCover (le_refl 1) hsub]
  unfold Deniable
  rw [Multiset.erase_cons_head]

/-- **Order recovery for hinge SGD (η = 1/2, two active features per example).** The weights
"1/2 at s and t, 1 elsewhere" are reached by some order of the training set iff its graph has a
Hamiltonian `s`–`t` path. -/
theorem hinge_twoPort_iff_hamPath [Fintype α] {c : Multiset (Finset α)}
    (hc2 : ∀ T ∈ c, T.card = 2) {s t : α} (hst : s ≠ t) :
    (∃ h : List (Finset α), (h : Multiset (Finset α)) = c ∧
        hrun (1 / 2) 0 (pos h) = fun p => (1 / 2) * ((hamState s t p : ℕ) : ℚ)) ↔
      ∃ P, HamPath c s t P := by
  have ht : ⌈(1 : ℚ) / (1 / 2)⌉₊ = 2 := by norm_num
  have hC : ⌈(1 : ℚ) / (1 / 2)⌉₊ ≤ 2 := by rw [ht]
  rw [hinge_reach_iff (by norm_num) hC c (hamState s t), ht]
  exact twoPort_lived_iff_hamPath (le_refl 2) hc2 hst


/-! ## Any sequence of examples, with repetitions (the feasibility notion of Thudi et al.)

A model is *feasible* from a dataset when some sequence of its examples, with repetitions and
without having to use every example, produces it. At `t = 1` this changes nothing: reaching
"one dose on `W`" by any such sequence is still an exact cover of `W`. -/

theorem count_le_cnt {S : Multiset (Finset α)} {T : Finset α} {p : α} (hp : p ∈ T) :
    S.count T ≤ cnt S p := by
  unfold cnt
  rw [← Multiset.count_filter_of_pos (p := fun U => p ∈ U) hp]
  exact Multiset.count_le_card _ _

/-- At `t = 1`, some sequence of examples of `c0` (any length, repetitions allowed) reaches the
state `ind W` iff `c0` contains an exact cover of `W`. -/
theorem anySequence_iff_exactCover {C : ℕ} (hC : 1 ≤ C) {c0 : Multiset (Finset α)}
    {W : Finset α} (hne : ∀ T ∈ c0, T.Nonempty) :
    (∃ h : List (Finset α), (∀ T ∈ h, T ∈ c0) ∧ (run 1 C 0 h).1 = ind W) ↔
      ∃ S ≤ c0, cnt S = ind W := by
  constructor
  · rintro ⟨h, hmem, hr⟩
    obtain ⟨e1, e2, -, l, el, vl⟩ := run_spec hC 0 h
    rw [cnt_zero] at e1 e2 el
    simp only [Multiset.zero_add] at e1
    set S := (run 1 C 0 h).2
    have hcS : cnt S = ind W := by rw [← e1, hr]
    have hSne : ∀ T ∈ S, T.Nonempty := fun T hT => validOrder_nonempty vl T (by
      rw [← Multiset.mem_coe, el]; exact hT)
    have hnd : S.Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      intro T
      by_cases hT : T ∈ S
      · obtain ⟨p, hp⟩ := hSne T hT
        have h1 := count_le_cnt (S := S) hp
        have h2 : cnt S p ≤ 1 := by rw [hcS]; unfold ind; split_ifs <;> omega
        omega
      · rw [Multiset.count_eq_zero.2 hT]; exact Nat.zero_le _
    refine ⟨S, (Multiset.le_iff_subset hnd).2 fun T hT => hmem T ?_, hcS⟩
    exact Multiset.mem_coe.1 (Multiset.mem_of_le e2 hT)
  · rintro ⟨S, hSc, hS⟩
    have hD : Degenerate 1 S := by
      rw [degenerate_one_iff, hS]; intro p; unfold ind; split_ifs <;> omega
    obtain ⟨l, hl, vl⟩ := degenerate_order hC _ S rfl hD
      (fun T hT => hne T (Multiset.mem_of_le hSc hT))
    refine ⟨l, fun T hT => Multiset.mem_of_le hSc (by rw [← hl]; exact Multiset.mem_coe.2 hT), ?_⟩
    have := run_valid hC [] 0 l vl
    rw [cnt_zero, List.append_nil] at this
    rw [this, Multiset.zero_add, hl, hS]
    rfl

/-- **Hinge SGD, Thudi et al.'s feasibility, η = 1.** Some sequence of positive examples of `c0`
(any length, repetitions allowed) trains the weights `ind W` iff `c0` contains an exact cover of
`W`. So exact (ε = 0) feasibility without a given example is NP-complete in this setting too. -/
theorem hinge_anySequence_iff_exactCover {c0 : Multiset (Finset α)} {W : Finset α}
    (hne : ∀ T ∈ c0, T.Nonempty) :
    (∃ h : List (Finset α), (∀ T ∈ h, T ∈ c0) ∧
        hrun 1 0 (pos h) = fun p => ((ind W p : ℕ) : ℚ)) ↔ ∃ S ≤ c0, cnt S = ind W := by
  have ht : ⌈(1 : ℚ) / 1⌉₊ = 1 := by norm_num
  have hC : ⌈(1 : ℚ) / 1⌉₊ ≤ 1 := by rw [ht]
  rw [← anySequence_iff_exactCover (le_refl 1) hne]
  constructor
  · rintro ⟨h, hmem, hw⟩
    rw [hrun_positive_zero one_pos hC] at hw
    simp only [one_mul] at hw
    rw [ht] at hw
    exact ⟨h, hmem, state_of_weights one_pos (by simpa using hw)⟩
  · rintro ⟨h, hmem, hr⟩
    refine ⟨h, hmem, ?_⟩
    rw [hrun_positive_zero one_pos hC, ht, hr]
    simp

end D1
