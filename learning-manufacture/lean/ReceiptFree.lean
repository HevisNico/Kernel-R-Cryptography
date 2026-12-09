import ZeroPort
import Deniability
import StrongClique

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
6. `free_deletion_complete`, `free_deletion_iff` (`t ≤ C`): if some lived past of `c.erase T` has a
   writer set that avoids a port `p` of `T`, that past ends with `p` at 0, and the zero port then
   certifies that `T` is not written; some free-order retraining without `T` leaves a port of `T` at
   0 iff some lived writer set of `c.erase T` avoids a port of `T`. On the one-cell network
   (`t = C = 1`): `oneCell_free_deletion_complete`, `oneCell_free_deletion_iff` (maximal packings,
   via `lived_iff_maxPacking`), `oneCell_free_deletion_iff_not_strong` (iff some port of `T` has a
   clique in `c.erase T` that is not strong, via `fixed_iff_strong`).
7. `deniable_no_receipt` (abstract), `no_receipt_of_indistinguishable` (worlds),
   `presence_sound_iff`, `deniable_no_receipt_free`, `lived_writer_no_receipt`: every sound presence
   certificate rejects a state at which `T` is deniable, even when `T` wrote there.
8. `verifiable_deletion_deniable_membership`: the design theorem in free order;
   `committed_membership_receipt`: on the same public data, the committed order gives a presence
   receipt (`Mattered`) for a lesson that free order denies.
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

/-! ## 5. Verifiable deletion in free order (any `t ≤ C`) -/

/-- A port carried by no writer reads 0. -/
theorem cnt_eq_zero_iff (S : Multiset (Finset α)) (p : α) : cnt S p = 0 ↔ ∀ U ∈ S, p ∉ U := by
  simp only [cnt, Multiset.card_eq_zero, Multiset.filter_eq_nil]

/-- In a lived past, a port avoided by every writer reads 0, and conversely. -/
theorem lived_zero_iff_avoid {t C : ℕ} (htC : t ≤ C) {c : Multiset (Finset α)} {g : α → ℕ}
    {S : Multiset (Finset α)} (hL : Lived t C c g S) (p : α) : g p = 0 ↔ ∀ U ∈ S, p ∉ U := by
  obtain ⟨-, -, rfl, -, -⟩ := (lived_iff htC c g S).1 hL
  exact cnt_eq_zero_iff S p

/-- **Deletion is certifiable in free order.** If some lived past of `c.erase T` (an order of the
curriculum without one copy of `T`) has a writer set that avoids a port `p` of `T`, then that past
ends with `p` at 0, and this reading certifies, for every history whatsoever, that `T` is not
written (`not_written_of_zero`). -/
theorem free_deletion_complete {t C : ℕ} (htC : t ≤ C) (hC : 1 ≤ C) {c : Multiset (Finset α)}
    {T : Finset α} {g : α → ℕ} {S : Multiset (Finset α)} (hL : Lived t C (c.erase T) g S)
    {p : α} (hpT : p ∈ T) (hp : ∀ U ∈ S, p ∉ U) :
    ∃ h : List (Finset α), (h : Multiset (Finset α)) = c.erase T ∧ (run t C 0 h).1 = g ∧
      g p = 0 ∧ ∀ h' : List (Finset α), (run t C 0 h').1 p = g p → T ∉ (run t C 0 h').2 := by
  have h0 := (lived_zero_iff_avoid htC hL p).2 hp
  obtain ⟨h, hh, hr⟩ := hL
  exact ⟨h, hh, by rw [hr], h0,
    fun h' hread => not_written_of_zero hC h' hpT (by rw [hread, h0])⟩

/-- **When can the deletion of `T` be certified in free order.** Some order of `c.erase T` leaves a
port of `T` at 0 iff some lived writer set of `c.erase T` avoids a port of `T`. -/
theorem free_deletion_iff {t C : ℕ} (htC : t ≤ C) (c : Multiset (Finset α)) (T : Finset α) :
    (∃ h : List (Finset α), (h : Multiset (Finset α)) = c.erase T ∧
        ∃ p ∈ T, (run t C 0 h).1 p = 0) ↔
      ∃ g S, Lived t C (c.erase T) g S ∧ ∃ p ∈ T, ∀ U ∈ S, p ∉ U := by
  constructor
  · rintro ⟨h, hh, p, hp, h0⟩
    have hL : Lived t C (c.erase T) (run t C 0 h).1 (run t C 0 h).2 := ⟨h, hh, rfl⟩
    exact ⟨_, _, hL, p, hp, (lived_zero_iff_avoid htC hL p).1 h0⟩
  · rintro ⟨g, S, hL, p, hp, hav⟩
    have h0 := (lived_zero_iff_avoid htC hL p).2 hav
    obtain ⟨h, hh, hr⟩ := hL
    exact ⟨h, hh, p, hp, by rw [hr]; exact h0⟩

/-! ## 6. Deniable membership: no sound presence certificate accepts a deniable state -/

section Abstract

variable {X Ω : Type*}

/-- **Deniable, hence no receipt (abstract).** Let `NoPastWithout x` say that the public data `x`
have no lived past without `T`. A presence certificate `cert` on public data is sound if it accepts
only such data. Then it rejects every `x` at which `T` is deniable. -/
theorem deniable_no_receipt (NoPastWithout cert : X → Prop)
    (hsound : ∀ x, cert x → NoPastWithout x) {x : X} (hd : ¬ NoPastWithout x) : ¬ cert x :=
  fun hc => hd (hsound x hc)

/-- **The information-theoretic form.** Worlds `ω` are seen through a public view. A certificate
is sound if it accepts the view of a world only when `T` is present in that world. If a world
without `T` has the same view as `ω`, no sound certificate accepts the view of `ω`, whatever the
verifier's computing power. -/
theorem no_receipt_of_indistinguishable (view : Ω → X) (Present : Ω → Prop) (cert : X → Prop)
    (hsound : ∀ ω, cert (view ω) → Present ω) {ω ω' : Ω} (hview : view ω' = view ω)
    (habs : ¬ Present ω') : ¬ cert (view ω) :=
  fun hc => habs (hsound ω' (hview ▸ hc))

end Abstract

/-- The two soundness notions coincide for the guarded learner in free order: a certificate on
public data `(c, g, T)` accepts only undeniable states iff it accepts no final state of a
retraining without `T` (an order of `c.erase T`). -/
theorem presence_sound_iff (t C : ℕ)
    (cert : Multiset (Finset α) → (α → ℕ) → Finset α → Prop) :
    (∀ c g T, cert c g T → Undeniable t C c g T) ↔
      ∀ c T (h : List (Finset α)), (h : Multiset (Finset α)) = c.erase T →
        ¬ cert c (run t C 0 h).1 T := by
  constructor
  · intro hs c T h hh hc
    exact (undeniable_iff_no_history t C c _ T).1 (hs c _ T hc) h hh rfl
  · intro hs c g T hc
    rw [undeniable_iff_no_history]
    intro h hh hg
    exact hs c T h hh (hg ▸ hc)

/-- **Deniable membership (instance).** Every sound presence certificate for the guarded learner
in free order rejects `(c, g, T)` when `T` is deniable at `g`. -/
theorem deniable_no_receipt_free {t C : ℕ}
    (cert : Multiset (Finset α) → (α → ℕ) → Finset α → Prop)
    (hsound : ∀ c g T, cert c g T → Undeniable t C c g T) {c : Multiset (Finset α)}
    {g : α → ℕ} {T : Finset α} (hd : Deniable t C c g T) : ¬ cert c g T :=
  deniable_no_receipt (fun x : Multiset (Finset α) × (α → ℕ) × Finset α =>
      Undeniable t C x.1 x.2.1 x.2.2) (fun x => cert x.1 x.2.1 x.2.2)
    (fun _ hx => hsound _ _ _ hx) (x := (c, g, T)) (fun hu => hu hd)

/-- **A writer without a receipt.** In the curriculum `{W, {0}, {1}}` at `t = C = 1`, `W` writes in
a lived past of the state "one dose on `W`", and every sound presence certificate rejects that
state. -/
theorem lived_writer_no_receipt
    (cert : Multiset (Finset (Fin 2)) → (Fin 2 → ℕ) → Finset (Fin 2) → Prop)
    (hsound : ∀ c g T, cert c g T → Undeniable 1 1 c g T) :
    Lived 1 1 (rfW ::ₘ rfC0) (ind rfW) {rfW} ∧ ¬ cert (rfW ::ₘ rfC0) (ind rfW) rfW :=
  ⟨lived_writer_deniable.1, deniable_no_receipt_free cert hsound lived_writer_deniable.2.2⟩

/-! ## 7. The design theorem: verifiable deletion, deniable membership -/

/-- **Verifiable deletion, deniable membership (free order).** For the guarded learner with
`t ≤ C`, `1 ≤ C`:
(i) *deletion is verifiable*: if a retraining without `T` has writers that avoid a port `p` of `T`,
its final state reads 0 at `p`, and that reading certifies, for every history, that `T` is not
written;
(ii) *exactly when*: some order of `c.erase T` leaves a port of `T` at 0 iff some lived writer set
of `c.erase T` avoids a port of `T`;
(iii) the zero-port reader is exact for its position (`zero_port_exact`);
(iv) *membership is deniable*: every sound presence certificate rejects every state at which `T`
is deniable. -/
theorem verifiable_deletion_deniable_membership {t C : ℕ} (htC : t ≤ C) (hC : 1 ≤ C) :
    (∀ (c : Multiset (Finset α)) (T : Finset α) (g : α → ℕ) (S : Multiset (Finset α)) (p : α),
      Lived t C (c.erase T) g S → p ∈ T → (∀ U ∈ S, p ∉ U) →
        g p = 0 ∧ ∀ h : List (Finset α), (run t C 0 h).1 p = g p → T ∉ (run t C 0 h).2) ∧
    (∀ (c : Multiset (Finset α)) (T : Finset α),
      (∃ h : List (Finset α), (h : Multiset (Finset α)) = c.erase T ∧
          ∃ p ∈ T, (run t C 0 h).1 p = 0) ↔
        ∃ g S, Lived t C (c.erase T) g S ∧ ∃ p ∈ T, ∀ U ∈ S, p ∉ U) ∧
    (∀ (T : Finset α) (r : α → ℕ), T.Nonempty → (∀ p ∈ T, r p ≤ t ∧ r p ≤ C) →
      ((∀ h : List (Finset α), T ∈ h → (∀ p ∈ T, (run t C 0 h).1 p = r p) →
        T ∉ (run t C 0 h).2) ↔ ∃ p ∈ T, r p = 0)) ∧
    (∀ cert : Multiset (Finset α) → (α → ℕ) → Finset α → Prop,
      (∀ c g T, cert c g T → Undeniable t C c g T) →
        ∀ c g T, Deniable t C c g T → ¬ cert c g T) := by
  refine ⟨fun c T g S p hL hpT hav => ?_, fun c T => free_deletion_iff htC c T,
    fun T r hT hr => zero_port_exact hC hT hr,
    fun cert hs c g T hd => deniable_no_receipt_free cert hs hd⟩
  obtain ⟨-, -, -, h0, hcert⟩ := free_deletion_complete htC hC hL hpT hav
  exact ⟨h0, hcert⟩

/-! ## 8. Contrast: the committed order gives a presence receipt -/

/-- The lessons of the contrast: `T = {0}`, `B = {1}`, `A = {0, 1}`, committed order `T, B, A`. -/
def cxT : Finset (Fin 2) := {0}
def cxB : Finset (Fin 2) := {1}
def cxA : Finset (Fin 2) := {0, 1}
def cxπ : List (Finset (Fin 2)) := [cxT, cxB, cxA]

/-- **Committed order: a receipt; free order: deniable.** At `t = C = 1`, under the committed
order `T, B, A`, `T` mattered (the replay without `T` ends elsewhere), so the replay is a sound
receipt of committed presence (`committed_undeniable_iff`); `T` wrote. On the same public data
`(c, g)` in free order, `T` is deniable (`A, B` reach `g`), so every sound free-order presence
certificate rejects it. -/
theorem committed_membership_receipt
    (cert : Multiset (Finset (Fin 2)) → (Fin 2 → ℕ) → Finset (Fin 2) → Prop)
    (hsound : ∀ c g T, cert c g T → Undeniable 1 1 c g T) :
    Mattered 1 1 cxπ cxT ∧
      (¬ ∃ h, CommittedAdmissible cxπ cxT h ∧ (run 1 1 0 h).1 = (run 1 1 0 cxπ).1) ∧
      cxT ∈ (run 1 1 0 cxπ).2 ∧
      Deniable 1 1 (cxπ : Multiset (Finset (Fin 2))) (run 1 1 0 cxπ).1 cxT ∧
      ¬ cert (cxπ : Multiset (Finset (Fin 2))) (run 1 1 0 cxπ).1 cxT := by
  have hm : Mattered 1 1 cxπ cxT := by decide
  have hd : Deniable 1 1 (cxπ : Multiset (Finset (Fin 2))) (run 1 1 0 cxπ).1 cxT :=
    ⟨{cxA}, [cxA, cxB], by decide, by decide⟩
  exact ⟨hm, (committed_undeniable_iff 1 1 (by decide) cxT).2 hm, mattered_written hm, hd,
    deniable_no_receipt_free cert hsound hd⟩

end D1

/-! ## 9. The one-cell network: deletion by maximal packings and strong cliques -/

namespace StrongClique

open M2
open scoped List

variable {α : Type} [Fintype α] [DecidableEq α]

/-- **Zero-port soundness on the cell.** If a port of `T` reads 0 after any history, `T` was not
kept (written) by the greedy learner along that history. -/
theorem oneCell_zero_port_sound (h : List (Finset α)) {T : Finset α} {p : α} (hp : p ∈ T)
    (h0 : h.foldl (fun g L => (HardHalf.oneCell α).step g L) (fun _ => 0) p = 0) :
    T ∉ kept ∅ h := by
  intro hT
  rw [oneCell_run] at h0
  have : p ∈ W h := by rw [W_eq]; exact mem_bigU.2 ⟨T, hT, hp⟩
  simp [HardHalf.ind, this] at h0

theorem oneCell_run_zero (c : List (Finset α)) (p : α) :
    c.foldl (fun g L => (HardHalf.oneCell α).step g L) (fun _ => 0) p = 0 ↔ p ∉ W c := by
  rw [oneCell_run]
  by_cases h : p ∈ W c <;> simp [HardHalf.ind, h]

/-- **Free deletion on the cell.** Let `c'` be the curriculum without `T` (non-empty lessons).
If some maximal packing `P` of `c'` avoids a port `p` of `T`, some order of `c'` lived on the cell
ends in the indicator of `⋃ P`, with `p` at 0, and that reading certifies for every history that
`T` was not written. -/
theorem oneCell_free_deletion_complete {c' P : List (Finset α)} (hP : MaxPacking c' P)
    {T : Finset α} {p : α} (hpT : p ∈ T) (hp : p ∉ bigU P) :
    ∃ c'', c'' ~ c' ∧
      c''.foldl (fun g L => (HardHalf.oneCell α).step g L) (fun _ => 0) = HardHalf.ind (bigU P) ∧
      c''.foldl (fun g L => (HardHalf.oneCell α).step g L) (fun _ => 0) p = 0 ∧
      ∀ h : List (Finset α),
        h.foldl (fun g L => (HardHalf.oneCell α).step g L) (fun _ => 0) p = 0 → T ∉ kept ∅ h := by
  obtain ⟨c'', hp'', hw⟩ := lived_of_maxPacking hP
  refine ⟨c'', hp'', by rw [oneCell_run, hw], (oneCell_run_zero c'' p).2 (hw ▸ hp),
    fun h h0 => oneCell_zero_port_sound h hpT h0⟩

/-- **Characterisation by maximal packings.** Some order of `c'` (the curriculum without `T`) lived
on the cell leaves a port of `T` at 0 iff some maximal packing of `c'` avoids a port of `T`. -/
theorem oneCell_free_deletion_iff {c' : List (Finset α)} (hne : ∀ L ∈ c', L.Nonempty)
    (T : Finset α) :
    (∃ c'', c'' ~ c' ∧ ∃ p ∈ T,
        c''.foldl (fun g L => (HardHalf.oneCell α).step g L) (fun _ => 0) p = 0) ↔
      ∃ P, MaxPacking c' P ∧ ∃ p ∈ T, p ∉ bigU P := by
  constructor
  · rintro ⟨c'', hp, p, hpT, h0⟩
    obtain ⟨hP, hU⟩ := maxPacking_of_perm hne hp
    exact ⟨_, hP, p, hpT, by rw [hU]; exact (oneCell_run_zero c'' p).1 h0⟩
  · rintro ⟨P, hP, p, hpT, hp⟩
    obtain ⟨c'', hp'', -, h0, -⟩ := oneCell_free_deletion_complete hP hpT hp
    exact ⟨c'', hp'', p, hpT, h0⟩

/-- **Deletion is certifiable in free order iff not every port of `T` is fixed.** Some order of
`c'` leaves a port of `T` at 0 on the cell iff some port of `T` has a clique in `c'` that is not
strong (`fixed_iff_strong`). If every port of `T` lies in a strong clique of `c'`, every retraining
without `T` writes all of `T`'s ports, and the zero port cannot certify the deletion. -/
theorem oneCell_free_deletion_iff_not_strong {c' : List (Finset α)} (hne : ∀ L ∈ c', L.Nonempty)
    (T : Finset α) :
    (∃ c'', c'' ~ c' ∧ ∃ p ∈ T,
        c''.foldl (fun g L => (HardHalf.oneCell α).step g L) (fun _ => 0) p = 0) ↔
      ∃ p ∈ T, ¬ Strong c' p := by
  constructor
  · rintro ⟨c'', hp, p, hpT, h0⟩
    refine ⟨p, hpT, fun hs => (oneCell_run_zero c'' p).1 h0 ((fixed_iff_strong hne p).2 hs c'' hp)⟩
  · rintro ⟨p, hpT, hs⟩
    rw [← fixed_iff_strong hne p] at hs
    simp only [Fixed, not_forall] at hs
    obtain ⟨c'', hp, hw⟩ := hs
    exact ⟨c'', hp, p, hpT, (oneCell_run_zero c'' p).2 hw⟩

end StrongClique
