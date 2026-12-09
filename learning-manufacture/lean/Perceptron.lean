import Deniability
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # B2: Rosenblatt's perceptron is the guarded learner on positive examples

Rosenblatt's rule with integer weights, binary inputs (an example is the set of its active
inputs, with a label), threshold `θ` and learning rate 1: predict 1 iff `∑_{i ∈ x} w i ≥ θ`; on a
missed positive add `x` to the weights, on a false positive subtract it. A positive learning
rate `η` only rescales the weights and the threshold, so the results below hold for every `η > 0`.

On positive examples, a mistake is exactly "the summed state of the lesson is below the
threshold", and the update is one whole dose on every active input: the silence guard, forward-only
writes and whole doses of kernel-R. So everything proved for the guarded learner transfers.

Main results
1. `prun_positive`: on positive examples the perceptron's weights are the guarded learner's state
   (threshold `t = θ`, any cap `C ≥ t`), for every order.
2. `perceptron_witness`, `perceptron_deniable_witness_iff_exactCover`: at `θ = 1`, a training set
   whose honest history is known contains an example that is deniable iff an exact cover exists.
   Deciding whether a perceptron's weights could have been trained without a given example is
   NP-complete, already for positive examples only; with negative examples allowed, these
   instances are still instances.
3. `second_pass_idle`: at `θ = 1`, after one pass over the training set the perceptron makes no
   further mistake on it, in any order: training to convergence is one pass, so the results above
   are about trained perceptrons, not only single-pass ones.
-/

namespace D1

variable {α : Type*} [DecidableEq α]

/-- One step of Rosenblatt's rule (integer weights, learning rate 1, threshold `θ`). -/
def pstep (θ : ℤ) (w : α → ℤ) (e : Finset α × Bool) : α → ℤ :=
  if e.2 = true ∧ ∑ i ∈ e.1, w i < θ then fun i => if i ∈ e.1 then w i + 1 else w i
  else if e.2 = false ∧ θ ≤ ∑ i ∈ e.1, w i then fun i => if i ∈ e.1 then w i - 1 else w i
  else w

/-- The perceptron run over a list of examples. -/
def prun (θ : ℤ) : (α → ℤ) → List (Finset α × Bool) → (α → ℤ)
  | w, [] => w
  | w, e :: h => prun θ (pstep θ w e) h

/-- Positive examples. -/
def pos (h : List (Finset α)) : List (Finset α × Bool) := h.map fun x => (x, true)

omit [DecidableEq α] in
theorem cast_load (g : α → ℕ) (T : Finset α) : ∑ i ∈ T, (g i : ℤ) = ((load g T : ℕ) : ℤ) := by
  unfold load; rw [Nat.cast_sum]

/-- **The bridge.** On positive examples, perceptron weights = guarded state. -/
theorem prun_positive {t C : ℕ} (htC : t ≤ C) : ∀ (A : Multiset (Finset α)) (h : List (Finset α)),
    prun (t : ℤ) (fun p => (cnt A p : ℤ)) (pos h) = fun p => ((run t C (cnt A) h).1 p : ℤ)
  | A, [] => rfl
  | A, T :: h => by
    simp only [pos, List.map_cons] at *
    rw [prun]
    by_cases hP : Passes t C (cnt A) T
    · have hs : ∑ i ∈ T, (cnt A i : ℤ) < (t : ℤ) := by rw [cast_load]; exact_mod_cast hP.1
      have hw : pstep (t : ℤ) (fun p => (cnt A p : ℤ)) (T, true) =
          fun p => (cnt (T ::ₘ A) p : ℤ) := by
        unfold pstep
        rw [ite_eq_left ⟨rfl, hs⟩]
        funext i; rw [cnt_cons]; split_ifs <;> simp
      rw [hw, run, ite_eq_left hP, write_cnt htC hP]
      exact prun_positive htC (T ::ₘ A) h
    · have hw : pstep (t : ℤ) (fun p => (cnt A p : ℤ)) (T, true) = fun p => (cnt A p : ℤ) := by
        unfold pstep
        by_cases hs : ∑ i ∈ T, (cnt A i : ℤ) < (t : ℤ)
        · -- below threshold but not passing: every port saturated, so T is empty
          have hl : load (cnt A) T < t := by rw [cast_load] at hs; exact_mod_cast hs
          have hT : T = ∅ := by
            by_contra hne
            obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.2 hne
            apply hP
            refine ⟨hl, p, hp, ?_⟩
            have := le_load (g := cnt A) hp
            omega
          subst hT
          rw [ite_eq_left ⟨rfl, hs⟩]
          funext i; simp
        · simp [hs]
      rw [hw, run, ite_eq_right hP]
      exact prun_positive htC A h

theorem prun_positive_zero {t C : ℕ} (htC : t ≤ C) (h : List (Finset α)) :
    prun (t : ℤ) 0 (pos h) = fun p => ((run t C 0 h).1 p : ℤ) := by
  have := prun_positive htC 0 h
  have h0 : (fun p => ((cnt (0 : Multiset (Finset α)) p : ℕ) : ℤ)) = 0 := by
    funext p; simp [cnt_zero]
  rw [h0, cnt_zero] at this
  exact this

/-! ## Deniability for the perceptron -/

/-- Integer weights of one dose on `W`. -/
def indZ (W : Finset α) : α → ℤ := fun p => ((ind W p : ℕ) : ℤ)

theorem lived_of_prun {t C : ℕ} (htC : t ≤ C) {c : Multiset (Finset α)} {g : α → ℕ}
    (h : List (Finset α)) (hh : (h : Multiset (Finset α)) = c)
    (hw : prun (t : ℤ) 0 (pos h) = fun p => (g p : ℤ)) : ∃ S, Lived t C c g S := by
  rw [prun_positive_zero htC] at hw
  refine ⟨(run t C 0 h).2, h, hh, ?_⟩
  have : (run t C 0 h).1 = g := by
    funext p; have := congrFun hw p; exact_mod_cast this
  rw [← this]

theorem prun_of_lived {t C : ℕ} (htC : t ≤ C) {c : Multiset (Finset α)} {g : α → ℕ}
    {S : Multiset (Finset α)} (hL : Lived t C c g S) :
    ∃ h : List (Finset α), (h : Multiset (Finset α)) = c ∧
      prun (t : ℤ) 0 (pos h) = fun p => (g p : ℤ) := by
  obtain ⟨h, hh, hr⟩ := hL
  exact ⟨h, hh, by rw [prun_positive_zero htC, hr]⟩

/-- At `θ = 1`, the honest history (the witness `W` first) trains the weights `indZ W`. -/
theorem perceptron_witness {c0 : Multiset (Finset α)} {W : Finset α}
    (hsub : ∀ T ∈ c0, T ⊆ W ∧ T.Nonempty) (hW : W.Nonempty) :
    ∃ h : List (Finset α), (h : Multiset (Finset α)) = W ::ₘ c0 ∧
      prun 1 0 (pos h) = indZ W := by
  obtain ⟨h, hh, hw⟩ := prun_of_lived (le_refl 1) (witness_lived (le_refl 1) hsub hW)
  exact ⟨h, hh, by rw [Nat.cast_one] at hw; rw [hw]; rfl⟩

/-- **Deniability for the perceptron is exact cover.** At `θ = 1`, the weights `indZ W` can be
trained from the positive examples `c0` (the training set without the witness `W`) iff `c0`
contains an exact cover of `W`. -/
theorem perceptron_deniable_witness_iff_exactCover {c0 : Multiset (Finset α)} {W : Finset α}
    (hsub : ∀ T ∈ c0, T ⊆ W ∧ T.Nonempty) :
    (∃ h : List (Finset α), (h : Multiset (Finset α)) = c0 ∧ prun 1 0 (pos h) = indZ W) ↔
      ∃ S ≤ c0, cnt S = ind W := by
  rw [← deniable_witness_iff_exactCover (le_refl 1) hsub]
  unfold Deniable
  rw [Multiset.erase_cons_head]
  constructor
  · rintro ⟨h, hh, hw⟩
    exact lived_of_prun (le_refl 1) h hh (by rw [Nat.cast_one]; exact hw)
  · rintro ⟨S, hL⟩
    obtain ⟨h, hh, hw⟩ := prun_of_lived (le_refl 1) hL
    rw [Nat.cast_one] at hw
    exact ⟨h, hh, hw⟩

/-! ## Training to convergence is one pass at θ = 1 -/

/-- At `t = 1`, after a pass every lesson of the pass is blocked. -/
theorem blocked_after_pass {C : ℕ} (hC : 1 ≤ C) (h : List (Finset α)) :
    ∀ T ∈ h, ¬ Passes 1 C (run 1 C 0 h).1 T := by
  obtain ⟨e1, e2, e3, l, el, vl⟩ := run_spec hC 0 h
  rw [cnt_zero] at e1 e2 e3 el
  simp only [Multiset.zero_add] at e1
  intro T hT hP
  by_cases hm : T ∈ (h : Multiset (Finset α)) - (run 1 C 0 h).2
  · exact e3 T hm hP
  · -- T is a writer: it holds a dose on each of its ports
    have hTS : T ∈ (run 1 C 0 h).2 := by
      rw [Multiset.mem_sub, not_lt] at hm
      exact Multiset.count_pos.1
        (lt_of_lt_of_le (Multiset.count_pos.2 (Multiset.mem_coe.2 hT)) hm)
    obtain ⟨p, hp, -⟩ := hP.2
    have h1 : 1 ≤ cnt (run 1 C 0 h).2 p := by
      have := cnt_cons T ((run 1 C 0 h).2.erase T) p
      rw [Multiset.cons_erase hTS, ite_eq_left hp] at this
      omega
    have := le_load (g := (run 1 C 0 h).1) hp
    rw [e1] at this hP
    have := hP.1
    omega

/-- **Second pass.** At `θ = 1`, a second pass over the training set, in any order, changes no
weight: the perceptron has converged after one pass. -/
theorem second_pass_idle (h h' : List (Finset α))
    (hh : (h' : Multiset (Finset α)) = (h : Multiset (Finset α))) :
    prun 1 (prun 1 0 (pos h)) (pos h') = prun 1 0 (pos h) := by
  have hC : (1 : ℕ) ≤ 1 := le_refl 1
  obtain ⟨e1, -, -, -⟩ := run_spec hC 0 h
  rw [cnt_zero] at e1
  simp only [Multiset.zero_add] at e1
  have hb := blocked_after_pass hC h
  change prun ((1 : ℕ) : ℤ) (prun ((1 : ℕ) : ℤ) 0 (pos h)) (pos h') =
    prun ((1 : ℕ) : ℤ) 0 (pos h)
  rw [prun_positive_zero hC h]
  have := prun_positive hC (run 1 1 0 h).2 h'
  rw [← e1] at this
  push_cast at this ⊢
  rw [this, run_blocked 1 1 _ h' (fun T hT => hb T (by
    rw [← Multiset.mem_coe, hh, Multiset.mem_coe] at *; exact hT))]

end D1
