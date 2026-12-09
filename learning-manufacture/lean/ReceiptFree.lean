import ZeroPort
import Deniability

/-! # Auditable without receipt: absence is certifiable, presence is not (free order)

Model of `OrderDegeneracy.lean` (dose 1, threshold `t`, cap `C`). The game is defined in
`notes/ReceiptFree.md`. Public: the curriculum `c` and the final state `g`. A lesson `T` is
**present** (undeniable) at `(c, g)` when no lived past of `c` without one copy of `T` ends in `g`;
it is **absent** (certainly not written) when no history that contains `T` and matches the readings
writes it.

Main results
1. `undeniable_iff_no_history`: `T` is undeniable iff no order of `c.erase T` reaches `g`;
   `undeniable_writer`: then `T` is a writer of every lived past of `c` that ends in `g`.
2. `undeniable_witness_iff_noExactCover`: on the witness gadget of `Deniability.lean`, `W` is
   undeniable iff the rest of the curriculum has no exact cover of `W`. With 3-port lessons this is
   the complement of X3C: certifying presence is coNP-hard (complexity on paper).
3. `lived_writer_deniable`: the trainer's own lived history, in which `T` writes, is not a receipt:
   on an explicit curriculum `T` writes in a lived past and is nevertheless deniable.
4. `committed_admissible_eq`, `committed_deniable_iff_replay`, `committed_undeniable_iff`: under a
   committed duplicate-free order `π`, the only admissible history without `T` is `π.erase T`, so
   presence ("`T` mattered") is decided by one replay; `mattered_written`: a lesson that mattered was
   written; `written_not_mattered`: the converse fails.
5. `free_order_receipt_free`, `committed_order_auditable`: the theorem pair.
-/

namespace D1

variable {α : Type*} [DecidableEq α]

/-! ## 1. Presence is the complement of deniability -/

/-- `T` is undeniable (present) at `(c, g)`: no lived past of `c` without one copy of `T` ends
in `g`. -/
def Undeniable (t C : ℕ) (c : Multiset (Finset α)) (g : α → ℕ) (T : Finset α) : Prop :=
  ¬ Deniable t C c g T

/-- **Presence = no admissible history without `T`.** `T` is undeniable iff no order of the
curriculum without one copy of `T`, run from the empty state, ends in `g`. -/
theorem undeniable_iff_no_history (t C : ℕ) (c : Multiset (Finset α)) (g : α → ℕ)
    (T : Finset α) :
    Undeniable t C c g T ↔
      ∀ h : List (Finset α), (h : Multiset (Finset α)) = c.erase T → (run t C 0 h).1 ≠ g := by
  unfold Undeniable Deniable Lived
  constructor
  · intro hu h hh hg
    exact hu ⟨(run t C 0 h).2, h, hh, by rw [← hg]⟩
  · rintro hno ⟨S, h, hh, hr⟩
    exact hno h hh (by rw [hr])

/-- **An undeniable lesson is a writer of every lived past.** If `T` is undeniable at `(c, g)`,
then in every lived past of `c` that ends in `g`, (a copy of) `T` writes. -/
theorem undeniable_writer {t C : ℕ} (htC : t ≤ C) {c : Multiset (Finset α)} {g : α → ℕ}
    {T : Finset α} (hu : Undeniable t C c g T) {S : Multiset (Finset α)} (hL : Lived t C c g S)
    (hTc : T ∈ c) : T ∈ S := by
  by_contra hTS
  apply hu
  refine deniable_of_nonwriter htC hL ?_
  rw [← Multiset.count_pos, Multiset.count_sub]
  have h1 := Multiset.count_pos.2 hTc
  have h2 : Multiset.count T S = 0 := Multiset.count_eq_zero.2 hTS
  omega

/-- **Certifying presence is the complement of exact cover.** On the witness gadget (`t = 1`,
lessons of `c0` nonempty and inside `W`), `W` is undeniable at "one dose on `W`" iff `c0` contains
no exact cover of `W`. With 3-port lessons, this is the complement of X3C. -/
theorem undeniable_witness_iff_noExactCover {C : ℕ} (hC : 1 ≤ C) {c0 : Multiset (Finset α)}
    {W : Finset α} (hsub : ∀ T ∈ c0, T ⊆ W ∧ T.Nonempty) :
    Undeniable 1 C (W ::ₘ c0) (ind W) W ↔ ¬ ∃ S ≤ c0, cnt S = ind W :=
  not_congr (deniable_witness_iff_exactCover hC hsub)

/-- The gadget state is lived with `W` as a writer, and presence of `W` there is exactly the
absence of an exact cover: an honest history handed over does not help to certify presence. -/
theorem witness_presence {C : ℕ} (hC : 1 ≤ C) {c0 : Multiset (Finset α)} {W : Finset α}
    (hsub : ∀ T ∈ c0, T ⊆ W ∧ T.Nonempty) (hW : W.Nonempty) :
    Lived 1 C (W ::ₘ c0) (ind W) {W} ∧
      (Undeniable 1 C (W ::ₘ c0) (ind W) W ↔ ¬ ∃ S ≤ c0, cnt S = ind W) :=
  ⟨witness_lived hC hsub hW, undeniable_witness_iff_noExactCover hC hsub⟩

/-! ## 2. Free order: a lived history with `T` is not a receipt -/

/-- Two ports, the witness `W = {0, 1}` and its exact cover `{0}`, `{1}`. -/
def rfW : Finset (Fin 2) := {0, 1}
def rfC0 : Multiset (Finset (Fin 2)) := {{0}, {1}}

theorem rfC0_sub : ∀ T ∈ rfC0, T ⊆ rfW ∧ T.Nonempty := by
  intro T hT
  simp only [rfC0, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hT
  rcases hT with rfl | rfl <;> exact ⟨by decide, by decide⟩

/-- **The trainer's lived history is not a receipt.** In the curriculum `{W, {0}, {1}}` at
`t = C = 1`, the state "one dose on `W`" has a lived past in which `W` writes (the history
`W, {0}, {1}`), and `W` is nevertheless deniable: `{0}, {1}` reach the same state without it. -/
theorem lived_writer_deniable :
    Lived 1 1 (rfW ::ₘ rfC0) (ind rfW) {rfW} ∧ rfW ∈ ({rfW} : Multiset (Finset (Fin 2))) ∧
      Deniable 1 1 (rfW ::ₘ rfC0) (ind rfW) rfW := by
  refine ⟨witness_lived le_rfl rfC0_sub (by decide), Multiset.mem_singleton_self _, ?_⟩
  refine (deniable_witness_iff_exactCover le_rfl rfC0_sub).2 ⟨rfC0, le_rfl, ?_⟩
  funext p
  fin_cases p <;> decide

/-- Hence a lived history that writes `T` does not imply that `T` is undeniable. -/
theorem lived_writer_not_undeniable :
    ¬ ∀ (c : Multiset (Finset (Fin 2))) (g : Fin 2 → ℕ) (S : Multiset (Finset (Fin 2)))
        (T : Finset (Fin 2)), Lived 1 1 c g S → T ∈ S → Undeniable 1 1 c g T := by
  intro hall
  obtain ⟨hL, hT, hD⟩ := lived_writer_deniable
  exact hall _ _ _ _ hL hT hD

/-! ## 3. Committed order: presence is a replay -/

section Committed

variable {β σ : Type*} [DecidableEq β]

/-- Under a committed order `π`, the histories admissible without `T` keep the committed order
of the rest: sublists of `π` with the multiset of `π` minus one copy of `T`. -/
def CommittedAdmissible (π : List β) (T : β) (h : List β) : Prop :=
  h.Sublist π ∧ (h : Multiset β) = (π : Multiset β).erase T

/-- **One admissible history.** If the committed order presents each lesson once, the only
admissible history without `T` is `π.erase T`. -/
theorem committed_admissible_eq {π : List β} (hπ : π.Nodup) (T : β) (h : List β) :
    CommittedAdmissible π T h ↔ h = π.erase T := by
  constructor
  · rintro ⟨hs, hm⟩
    have hperm : h.Perm (π.erase T) := by
      rw [← Multiset.coe_eq_coe, hm, Multiset.coe_erase]
    exact (hπ.perm_iff_eq_of_sublist hs (List.erase_sublist)).1 hperm
  · rintro rfl
    exact ⟨List.erase_sublist, by rw [Multiset.coe_erase]⟩

/-- **Committed deniability is one replay**, for any deterministic learner `F` (a function from
histories to states). -/
theorem committed_deniable_iff_replay (F : List β → σ) {π : List β} (hπ : π.Nodup) (T : β)
    (g : σ) : (∃ h, CommittedAdmissible π T h ∧ F h = g) ↔ F (π.erase T) = g := by
  constructor
  · rintro ⟨h, hA, hF⟩
    rw [← (committed_admissible_eq hπ T h).1 hA]; exact hF
  · intro hF
    exact ⟨π.erase T, (committed_admissible_eq hπ T _).2 rfl, hF⟩

end Committed

/-- `T` mattered under the committed order `π`: removing it changes the replayed state. -/
def Mattered (t C : ℕ) (π : List (Finset α)) (T : Finset α) : Prop :=
  (run t C 0 π).1 ≠ (run t C 0 (π.erase T)).1

/-- Presence under a committed order is decidable by two replays (finite port sets). -/
instance [Fintype α] (t C : ℕ) (π : List (Finset α)) (T : Finset α) :
    Decidable (Mattered t C π T) := by
  unfold Mattered; infer_instance

/-- **Committed presence is the replay test.** For the guarded learner under a duplicate-free
committed order `π`, at the public state `g = replay(π)`, `T` is undeniable (no admissible history
without `T` reaches `g`) iff `T` mattered: `replay(π) ≠ replay(π.erase T)`. -/
theorem committed_undeniable_iff (t C : ℕ) {π : List (Finset α)} (hπ : π.Nodup)
    (T : Finset α) :
    (¬ ∃ h, CommittedAdmissible π T h ∧ (run t C 0 h).1 = (run t C 0 π).1) ↔
      Mattered t C π T := by
  rw [committed_deniable_iff_replay (fun h => (run t C 0 h).1) hπ T]
  exact ⟨fun h e => h e.symm, fun h e => h e.symm⟩

/-- Removing a lesson that never wrote leaves the replayed state unchanged. -/
theorem run_erase_nonwriter (t C : ℕ) (T : Finset α) :
    ∀ (g : α → ℕ) (π : List (Finset α)), T ∉ (run t C g π).2 →
      (run t C g (π.erase T)).1 = (run t C g π).1
  | g, [], _ => rfl
  | g, U :: π, hw => by
    by_cases hUT : U = T
    · subst hUT
      rw [List.erase_cons_head]
      rw [run] at hw ⊢
      split_ifs at hw ⊢ with hP
      · exact absurd (Multiset.mem_cons_self _ _) hw
      · rfl
    · rw [List.erase_cons_tail (by simpa using hUT)]
      rw [run] at hw
      rw [run, run]
      split_ifs at hw ⊢ with hP
      · exact run_erase_nonwriter t C T _ π (fun h => hw (Multiset.mem_cons_of_mem h))
      · exact run_erase_nonwriter t C T g π hw

/-- **A lesson that mattered was written.** If removing `T` from the committed order changes the
replayed state, then `T` is a writer of the replay of `π`. -/
theorem mattered_written {t C : ℕ} {π : List (Finset α)} {T : Finset α}
    (hm : Mattered t C π T) : T ∈ (run t C 0 π).2 := by
  by_contra hw
  exact hm (run_erase_nonwriter t C T 0 π hw).symm

/-- **Written does not mean mattered.** At `t = 2`, `C = 1`, in the committed order
`{0}, {0, 1}`, the lesson `{0}` writes, yet removing it leaves the same final state: `{0, 1}`
then writes both ports. -/
theorem written_not_mattered :
    ({0} : Finset (Fin 2)) ∈ (run 2 1 0 [{0}, {0, 1}]).2 ∧
      ¬ Mattered 2 1 [({0} : Finset (Fin 2)), {0, 1}] {0} := by
  decide

/-! ## 4. The theorem pair -/

/-- **Free order: auditable without receipt.** (i) Absence is certified by reading the ports of
`T`, soundly and completely for that position (`zero_port_exact`). (ii) Presence of the witness
lesson is the absence of an exact cover (complement of X3C: coNP-hard to certify). (iii) A lived
history in which `T` writes, the trainer's best evidence, does not certify presence. -/
theorem free_order_receipt_free {C : ℕ} (hC : 1 ≤ C) :
    (∀ (t : ℕ) (T : Finset α) (r : α → ℕ), T.Nonempty → (∀ p ∈ T, r p ≤ t ∧ r p ≤ C) →
      ((∀ h : List (Finset α), T ∈ h → (∀ p ∈ T, (run t C 0 h).1 p = r p) →
        T ∉ (run t C 0 h).2) ↔ ∃ p ∈ T, r p = 0)) ∧
    (∀ (c0 : Multiset (Finset α)) (W : Finset α), (∀ T ∈ c0, T ⊆ W ∧ T.Nonempty) →
      (Undeniable 1 C (W ::ₘ c0) (ind W) W ↔ ¬ ∃ S ≤ c0, cnt S = ind W)) ∧
    ¬ ∀ (c : Multiset (Finset (Fin 2))) (g : Fin 2 → ℕ) (S : Multiset (Finset (Fin 2)))
        (T : Finset (Fin 2)), Lived 1 1 c g S → T ∈ S → Undeniable 1 1 c g T :=
  ⟨fun _ _ _ hT hr => zero_port_exact hC hT hr,
    fun _ _ hsub => undeniable_witness_iff_noExactCover hC hsub,
    lived_writer_not_undeniable⟩

/-- **Committed order: both are certified by replay.** Under a duplicate-free committed order `π`
with public state `replay(π)`: (i) presence (no admissible history without `T` reaches the state)
is exactly `Mattered`, two replays, decidable for finitely many ports; (ii) a lesson that mattered
was written; (iii) absence is still certified by a zero port. -/
theorem committed_order_auditable [Fintype α] (t : ℕ) {C : ℕ} (hC : 1 ≤ C)
    {π : List (Finset α)} (hπ : π.Nodup) (T : Finset α) :
    ((¬ ∃ h, CommittedAdmissible π T h ∧ (run t C 0 h).1 = (run t C 0 π).1) ↔
      Mattered t C π T) ∧
    Nonempty (Decidable (Mattered t C π T)) ∧
    (Mattered t C π T → T ∈ (run t C 0 π).2) ∧
    (∀ p ∈ T, (run t C 0 π).1 p = 0 → T ∉ (run t C 0 π).2) :=
  ⟨committed_undeniable_iff t C hπ T, ⟨inferInstance⟩, mattered_written,
    fun _ hp h0 => not_written_of_zero hC π hp h0⟩

end D1
