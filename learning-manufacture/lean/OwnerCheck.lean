import OrderDegeneracy

/-! # The owner's check: a zero port proves that a lesson was never written

Model of `OrderDegeneracy.lean`: dose 1, threshold `t`, cap `C`. A lesson that writes adds one
dose to each of its ports, capped at `C`; gains never decrease.

**Setting.** A data owner holds a lesson `T` and can read the ports of the body that serves a model.
The rest of the training data is private. The owner reads only the ports of `T`.

**Main results** (`1 ≤ C`; every theorem holds for every threshold `t`)
1. `run_writer_ports`: if `T` is written at any point of a run, every port of `T` is at least 1 in
   the final state.
2. `not_written_of_zero`: **the owner's check.** If some port of `T` reads 0, then `T` was never
   written, whatever the history: any order, any other lessons, any continuation.
3. `mrun_not_written_of_zero`: the same when the history mixes learning steps with direct writes that
   only raise gains (a second door that cannot lower a gain). Irreversibility alone makes the check
   sound.
4. `tag_iff`: with a tag port that only `T` carries, the tag reads nonzero iff `T` was written. After
   an honest unlearning (a history without `T`) the check therefore always concludes.

What the check does not say: it does not certify that the body is the state of a retraining without
`T`; and it concerns the lesson `T` as presented, not a modified copy of it.
-/

namespace D1

variable {α : Type*} [DecidableEq α]

/-! ## One write -/

theorem write_le_cap {C : ℕ} {g : α → ℕ} (hg : ∀ p, g p ≤ C) (T : Finset α) (p : α) :
    write C g T p ≤ C := by
  unfold write
  by_cases hp : p ∈ T
  · rw [ite_eq_left hp]; exact min_le_left _ _
  · rw [ite_eq_right hp]; exact hg p

theorem le_write {C : ℕ} {g : α → ℕ} (hg : ∀ p, g p ≤ C) (T : Finset α) (p : α) :
    g p ≤ write C g T p := by
  unfold write
  by_cases hp : p ∈ T
  · rw [ite_eq_left hp]; exact le_min (hg p) (Nat.le_succ _)
  · rw [ite_eq_right hp]

theorem one_le_write {C : ℕ} (hC : 1 ≤ C) (g : α → ℕ) {T : Finset α} {p : α} (hp : p ∈ T) :
    1 ≤ write C g T p := by
  unfold write
  rw [ite_eq_left hp]
  exact le_min hC (Nat.le_add_left 1 _)

/-! ## A run: bounded, monotone, and writers leave their mark -/

theorem run_le_cap (t C : ℕ) :
    ∀ (g : α → ℕ) (h : List (Finset α)), (∀ p, g p ≤ C) → ∀ p, (run t C g h).1 p ≤ C
  | g, [], hg, p => hg p
  | g, T :: h, hg, p => by
    rw [run]
    split_ifs with hP
    · exact run_le_cap t C (write C g T) h (write_le_cap hg T) p
    · exact run_le_cap t C g h hg p

theorem run_mono (t C : ℕ) :
    ∀ (g : α → ℕ) (h : List (Finset α)), (∀ p, g p ≤ C) → ∀ p, g p ≤ (run t C g h).1 p
  | g, [], hg, p => le_rfl
  | g, T :: h, hg, p => by
    rw [run]
    split_ifs with hP
    · exact (le_write hg T p).trans (run_mono t C (write C g T) h (write_le_cap hg T) p)
    · exact run_mono t C g h hg p

theorem mem_of_mem_run (t C : ℕ) :
    ∀ (g : α → ℕ) (h : List (Finset α)) (U : Finset α), U ∈ (run t C g h).2 → U ∈ h
  | g, [], U, hU => by simp [run] at hU
  | g, T :: h, U, hU => by
    rw [run] at hU
    split_ifs at hU with hP
    · rcases Multiset.mem_cons.1 hU with rfl | hU
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_of_mem_run t C _ h U hU)
    · exact List.mem_cons_of_mem _ (mem_of_mem_run t C g h U hU)

/-- **A writer leaves its mark.** If `T` is written at any point of a run, every port of `T` is at
least 1 at the end. -/
theorem run_writer_ports {t C : ℕ} (hC : 1 ≤ C) :
    ∀ (g : α → ℕ) (h : List (Finset α)), (∀ p, g p ≤ C) → ∀ T ∈ (run t C g h).2,
      ∀ p ∈ T, 1 ≤ (run t C g h).1 p
  | g, [], hg, T, hT, p, hp => by simp [run] at hT
  | g, U :: h, hg, T, hT, p, hp => by
    rw [run] at hT ⊢
    split_ifs at hT ⊢ with hP
    · rcases Multiset.mem_cons.1 hT with rfl | hT
      · exact (one_le_write hC g hp).trans (run_mono t C _ h (write_le_cap hg _) p)
      · exact run_writer_ports hC _ h (write_le_cap hg U) T hT p hp
    · exact run_writer_ports hC g h hg T hT p hp

/-- **The owner's check.** If a port of `T` reads 0 at the end of a run from the empty state, `T`
was never written in that run, whatever its order, its other lessons or its continuation. -/
theorem not_written_of_zero {t C : ℕ} (hC : 1 ≤ C) (h : List (Finset α)) {T : Finset α} {p : α}
    (hp : p ∈ T) (h0 : (run t C 0 h).1 p = 0) : T ∉ (run t C 0 h).2 := by
  intro hT
  have := run_writer_ports hC 0 h (fun _ => Nat.zero_le _) T hT p hp
  omega

/-! ## Learning mixed with direct upward writes (a second door that cannot lower a gain) -/

/-- A step of a body's life: a lesson through the learning rule, or a direct write that adds `δ`
to the gains (capped at `C`). -/
inductive Step (α : Type*)
  | learn : Finset α → Step α
  | raise : (α → ℕ) → Step α

/-- A direct write: gains only go up, capped at `C`. -/
def raise (C : ℕ) (g δ : α → ℕ) : α → ℕ := fun p => min C (g p + δ p)

/-- Run a mixed life: final state and the multiset of written lessons. -/
def mrun (t C : ℕ) : (α → ℕ) → List (Step α) → (α → ℕ) × Multiset (Finset α)
  | g, [] => (g, 0)
  | g, Step.learn T :: h =>
    if Passes t C g T then ((mrun t C (write C g T) h).1, T ::ₘ (mrun t C (write C g T) h).2)
    else mrun t C g h
  | g, Step.raise δ :: h => mrun t C (raise C g δ) h

omit [DecidableEq α] in
theorem raise_le_cap (C : ℕ) (g δ : α → ℕ) (p : α) : raise C g δ p ≤ C := min_le_left _ _

omit [DecidableEq α] in
theorem le_raise {C : ℕ} {g : α → ℕ} (hg : ∀ p, g p ≤ C) (δ : α → ℕ) (p : α) :
    g p ≤ raise C g δ p := le_min (hg p) (Nat.le_add_right _ _)

theorem mrun_le_cap (t C : ℕ) :
    ∀ (g : α → ℕ) (h : List (Step α)), (∀ p, g p ≤ C) → ∀ p, (mrun t C g h).1 p ≤ C
  | g, [], hg, p => hg p
  | g, Step.learn T :: h, hg, p => by
    rw [mrun]
    split_ifs with hP
    · exact mrun_le_cap t C (write C g T) h (write_le_cap hg T) p
    · exact mrun_le_cap t C g h hg p
  | g, Step.raise δ :: h, hg, p => by
    rw [mrun]
    exact mrun_le_cap t C (raise C g δ) h (raise_le_cap C g δ) p

theorem mrun_mono (t C : ℕ) :
    ∀ (g : α → ℕ) (h : List (Step α)), (∀ p, g p ≤ C) → ∀ p, g p ≤ (mrun t C g h).1 p
  | g, [], hg, p => le_rfl
  | g, Step.learn T :: h, hg, p => by
    rw [mrun]
    split_ifs with hP
    · exact (le_write hg T p).trans (mrun_mono t C (write C g T) h (write_le_cap hg T) p)
    · exact mrun_mono t C g h hg p
  | g, Step.raise δ :: h, hg, p => by
    rw [mrun]
    exact (le_raise hg δ p).trans (mrun_mono t C (raise C g δ) h (raise_le_cap C g δ) p)

theorem mrun_writer_ports {t C : ℕ} (hC : 1 ≤ C) :
    ∀ (g : α → ℕ) (h : List (Step α)), (∀ p, g p ≤ C) → ∀ T ∈ (mrun t C g h).2,
      ∀ p ∈ T, 1 ≤ (mrun t C g h).1 p
  | g, [], hg, T, hT, p, hp => by simp [mrun] at hT
  | g, Step.learn U :: h, hg, T, hT, p, hp => by
    rw [mrun] at hT ⊢
    split_ifs at hT ⊢ with hP
    · rcases Multiset.mem_cons.1 hT with rfl | hT
      · exact (one_le_write hC g hp).trans (mrun_mono t C _ h (write_le_cap hg _) p)
      · exact mrun_writer_ports hC _ h (write_le_cap hg U) T hT p hp
    · exact mrun_writer_ports hC g h hg T hT p hp
  | g, Step.raise δ :: h, hg, T, hT, p, hp => by
    rw [mrun] at hT ⊢
    exact mrun_writer_ports hC _ h (raise_le_cap C g δ) T hT p hp

/-- **The owner's check survives a second door that only raises gains.** -/
theorem mrun_not_written_of_zero {t C : ℕ} (hC : 1 ≤ C) (h : List (Step α)) {T : Finset α} {p : α}
    (hp : p ∈ T) (h0 : (mrun t C 0 h).1 p = 0) : T ∉ (mrun t C 0 h).2 := by
  intro hT
  have := mrun_writer_ports hC 0 h (fun _ => Nat.zero_le _) T hT p hp
  omega

/-! ## A private tag port: the check always concludes after an honest unlearning -/

/-- A port that no writer carries keeps its value. -/
theorem run_untouched (t C : ℕ) {q : α} :
    ∀ (g : α → ℕ) (h : List (Finset α)), (∀ U ∈ (run t C g h).2, q ∉ U) → (run t C g h).1 q = g q
  | g, [], _ => rfl
  | g, T :: h, hw => by
    rw [run] at hw ⊢
    split_ifs at hw ⊢ with hP
    · have hq : q ∉ T := hw T (Multiset.mem_cons_self _ _)
      have h1 := run_untouched t C (write C g T) h (fun U hU => hw U (Multiset.mem_cons_of_mem hU))
      show (run t C (write C g T) h).1 q = g q
      rw [h1]; unfold write; rw [ite_eq_right hq]
    · exact run_untouched t C g h hw

/-- **Tag port.** If `q ∈ T` and every lesson of the history that carries `q` is `T`, then `q`
reads nonzero iff `T` was written. In particular, after a history without `T`, `q` reads 0 and
the owner's check concludes. -/
theorem tag_iff {t C : ℕ} (hC : 1 ≤ C) (h : List (Finset α)) {T : Finset α} {q : α} (hq : q ∈ T)
    (htag : ∀ U ∈ h, q ∈ U → U = T) :
    (run t C 0 h).1 q ≠ 0 ↔ T ∈ (run t C 0 h).2 := by
  constructor
  · intro hne
    by_contra hT
    apply hne
    have h1 : (run t C 0 h).1 q = (0 : α → ℕ) q := by
      apply run_untouched
      intro U hU hqU
      have hUT := htag U (mem_of_mem_run t C 0 h U hU) hqU
      subst hUT
      exact hT hU
    simpa using h1
  · intro hT
    have := run_writer_ports hC 0 h (fun _ => Nat.zero_le _) T hT q hq
    omega

end D1
