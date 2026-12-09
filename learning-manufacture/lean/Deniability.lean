import OrderDegeneracy

/-! # B1: deniable lessons — could the learner have reached its state without a given lesson?

Model of `OrderDegeneracy.lean` (dose 1, threshold `t`, cap `C`, `t ≤ C`).

A lesson `T` of the curriculum `c` is **deniable** at a public state `g` when `g` has a lived
past in the curriculum without (one copy of) `T`. This is the question an audit of machine
unlearning asks ("could this state have been trained without that example?"), and the spoofing
question of proof-of-learning ("is there another training history for the same state?").

Main results
1. `deniable_of_nonwriter`, `lived_of_deniable`: for a guarded learner, a lesson that is a
   non-writer in some lived past is deniable, and a deniable lesson that is blocked at `g` is a
   non-writer in some lived past of the full curriculum.
2. `runU_order_free`, `unguarded_deniable_iff`: without the silence guard (write unless every port
   is saturated), every order of the curriculum ends in `min C (cnt c)`. Forging a history is
   trivial (any order) and deniability is one count check.
3. `witness_lived`, `deniable_witness_iff_exactCover`: for the guarded learner at `t = 1`, add to a
   curriculum `c0` of nonempty lessons inside `W` the witness lesson `W` itself. The state
   "one dose on `W`" is then lived, with `W` as its only writer, and `W` is deniable iff `c0`
   contains an exact cover of `W`. With 3-port lessons this is X3C: deciding deniability is
   NP-complete even when one honest history is handed over.
-/

namespace D1

variable {α : Type*} [DecidableEq α]

/-- `T` is deniable at `(c, g)`: `g` has a lived past in `c` without one copy of `T`. -/
def Deniable (t C : ℕ) (c : Multiset (Finset α)) (g : α → ℕ) (T : Finset α) : Prop :=
  ∃ S, Lived t C (c.erase T) g S

/-! ## Guarded learner: deniable lessons and non-writers -/

theorem le_erase_of_mem_sub {S c : Multiset (Finset α)} {T : Finset α} (hS : S ≤ c)
    (hT : T ∈ c - S) : S ≤ c.erase T := by
  rw [Multiset.le_iff_count]
  intro x
  have h1 := Multiset.le_iff_count.1 hS x
  by_cases hx : x = T
  · subst hx
    have h2 := Multiset.count_pos.2 hT
    rw [Multiset.count_sub] at h2
    rw [Multiset.count_erase_self]
    omega
  · rw [Multiset.count_erase_of_ne hx]; exact h1

/-- A non-writer of some lived past is deniable. -/
theorem deniable_of_nonwriter {t C : ℕ} (htC : t ≤ C) {c : Multiset (Finset α)} {g : α → ℕ}
    {S : Multiset (Finset α)} {T : Finset α} (hL : Lived t C c g S) (hT : T ∈ c - S) :
    Deniable t C c g T := by
  obtain ⟨hSc, hne, hg, hb, hD⟩ := (lived_iff htC c g S).1 hL
  refine ⟨S, (lived_iff htC _ g S).2 ⟨le_erase_of_mem_sub hSc hT, hne, hg, fun U hU => ?_, hD⟩⟩
  exact hb U (Multiset.mem_of_le (tsub_le_tsub_right (Multiset.erase_le T c) S) hU)

/-- A deniable lesson that is blocked at `g` is a non-writer of some lived past of the full
curriculum. -/
theorem lived_of_deniable {t C : ℕ} (htC : t ≤ C) {c : Multiset (Finset α)} {g : α → ℕ}
    {S : Multiset (Finset α)} {T : Finset α} (hTc : T ∈ c) (hL : Lived t C (c.erase T) g S)
    (hblock : ¬ Passes t C g T) : Lived t C c g S ∧ T ∈ c - S := by
  obtain ⟨hSc, hne, hg, hb, hD⟩ := (lived_iff htC _ g S).1 hL
  have hSc' : S ≤ c := hSc.trans (Multiset.erase_le T c)
  have hsub : c - S = T ::ₘ (c.erase T - S) := by
    conv_lhs => rw [← Multiset.cons_erase hTc]
    exact Multiset.cons_sub_of_le T hSc
  refine ⟨(lived_iff htC c g S).2 ⟨hSc', hne, hg, fun U hU => ?_, hD⟩, ?_⟩
  · rw [hsub] at hU
    rcases Multiset.mem_cons.1 hU with rfl | hU
    · exact hblock
    · exact hb U hU
  · rw [hsub]; exact Multiset.mem_cons_self _ _

/-! ## Control: without the silence guard, the past is a count -/

/-- The unguarded learner: every lesson writes one dose on each of its ports, capped at `C`
(a lesson whose ports are all saturated changes nothing). -/
def runU (C : ℕ) : (α → ℕ) → List (Finset α) → (α → ℕ)
  | g, [] => g
  | g, T :: h => runU C (write C g T) h

theorem runU_cnt (C : ℕ) : ∀ (A : Multiset (Finset α)) (h : List (Finset α)),
    runU C (fun p => min C (cnt A p)) h =
      fun p => min C (cnt (A + (h : Multiset (Finset α))) p)
  | A, [] => by simp [runU]
  | A, T :: h => by
    have hw : write C (fun p => min C (cnt A p)) T = fun p => min C (cnt (T ::ₘ A) p) := by
      funext p
      unfold write
      rw [cnt_cons]
      by_cases hp : p ∈ T
      · simp only [hp, ite_true]; omega
      · simp [hp]
    rw [runU, hw, runU_cnt C (T ::ₘ A) h, ← Multiset.cons_coe, Multiset.add_cons,
      Multiset.cons_add]

/-- **Order-free.** Without the guard, every order of the curriculum ends in `min C (cnt c)`. -/
theorem runU_order_free (C : ℕ) (c : Multiset (Finset α)) (h : List (Finset α))
    (hh : (h : Multiset (Finset α)) = c) : runU C 0 h = fun p => min C (cnt c p) := by
  have := runU_cnt C 0 h
  simp only [cnt_zero, Pi.zero_apply, Nat.min_zero, zero_add, hh] at this
  rw [← this]
  congr 1

/-- **Deniability without the guard is a count.** `g` is reached from the curriculum without one
copy of `T` iff `g = min C (cnt (c.erase T))`. -/
theorem unguarded_deniable_iff (C : ℕ) (c : Multiset (Finset α)) (g : α → ℕ) (T : Finset α) :
    (∃ h : List (Finset α), (h : Multiset (Finset α)) = c.erase T ∧ runU C 0 h = g) ↔
      g = fun p => min C (cnt (c.erase T) p) := by
  constructor
  · rintro ⟨h, hh, rfl⟩; exact runU_order_free C _ h hh
  · intro hg
    refine ⟨(c.erase T).toList, Multiset.coe_toList _, ?_⟩
    rw [runU_order_free C _ _ (Multiset.coe_toList _), hg]

/-! ## Guarded learner: deniability is NP-hard even with an honest history in hand -/

/-- One dose on every port of `W`. -/
def ind (W : Finset α) : α → ℕ := fun p => if p ∈ W then 1 else 0

theorem load_ind_pos {W T : Finset α} (hT : T ⊆ W) (hne : T.Nonempty) : 1 ≤ load (ind W) T := by
  obtain ⟨p, hp⟩ := hne
  have := le_load (g := ind W) hp
  simp only [ind, hT hp, ite_true] at this
  exact this

/-- The witness lesson `W` alone lives the state `ind W`. -/
theorem witness_lived {C : ℕ} (hC : 1 ≤ C) {c0 : Multiset (Finset α)} {W : Finset α}
    (hsub : ∀ T ∈ c0, T ⊆ W ∧ T.Nonempty) (hW : W.Nonempty) :
    Lived 1 C (W ::ₘ c0) (ind W) {W} := by
  have hcnt : ind W = cnt ({W} : Multiset (Finset α)) := by
    funext p
    rw [← Multiset.cons_zero, cnt_cons, cnt_zero]
    simp [ind]
  refine (lived_iff hC _ _ _).2 ⟨?_, ?_, hcnt, ?_, ?_⟩
  · rw [← Multiset.cons_zero]; exact Multiset.cons_le_cons W (Multiset.zero_le _)
  · intro T hT; rw [Multiset.mem_singleton] at hT; rw [hT]; exact hW
  · intro T hT hP
    rw [← Multiset.cons_zero, Multiset.sub_cons, Multiset.erase_cons_head,
      Multiset.sub_zero] at hT
    have := load_ind_pos (hsub T hT).1 (hsub T hT).2
    exact absurd hP.1 (by omega)
  · rw [degenerate_one_iff, ← hcnt]
    intro p; unfold ind; split_ifs <;> omega

/-- **Deniability of the witness is exact cover.** At `t = 1`, the witness lesson `W` is deniable
at `ind W` iff the rest of the curriculum contains an exact cover of `W`. -/
theorem deniable_witness_iff_exactCover {C : ℕ} (hC : 1 ≤ C) {c0 : Multiset (Finset α)}
    {W : Finset α} (hsub : ∀ T ∈ c0, T ⊆ W ∧ T.Nonempty) :
    Deniable 1 C (W ::ₘ c0) (ind W) W ↔ ∃ S ≤ c0, cnt S = ind W := by
  unfold Deniable
  rw [Multiset.erase_cons_head]
  constructor
  · rintro ⟨S, hL⟩
    obtain ⟨hSc, -, hg, -, -⟩ := (lived_iff hC c0 _ S).1 hL
    exact ⟨S, hSc, hg.symm⟩
  · rintro ⟨S, hSc, hS⟩
    refine ⟨S, (lived_iff hC c0 _ S).2 ⟨hSc, fun T hT => (hsub T (Multiset.mem_of_le hSc hT)).2,
      hS.symm, fun T hT hP => ?_, ?_⟩⟩
    · have hT' := Multiset.mem_of_le (Multiset.sub_le_self _ _) hT
      have := load_ind_pos (hsub T hT').1 (hsub T hT').2
      exact absurd hP.1 (by omega)
    · rw [degenerate_one_iff, hS]
      intro p; unfold ind; split_ifs <;> omega

end D1
