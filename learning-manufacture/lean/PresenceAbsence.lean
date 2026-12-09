import PresenceHard

/-! # Absence cheap, presence hard, in one published state

`PresenceHard.lean` puts the guarded learner (`t = 1`) on the curriculum `W* ::ₘ E(S, y)` in the
state `ind W*` (one dose on every port). There, presence of `W*` is exponentially hard to certify
in Res(⊕) on random wirings, but every port carries a dose, so no lesson has a zero port and the
instance does not exhibit the one-port deletion certificate of `ReceiptFree.lean`.

This file adds `r` fresh ports outside `W*` and, for every lesson `L` of `E(S, y)` and every fresh
port `i`, the **decoy** `L ∪ {⊥_i}` (a copy of the gadget lesson extended by the fresh port). The
published state is still `ind W*` (fresh ports at 0), lived with `W*` as its only writer. In that
one state:

* every decoy has a one-port certificate of absence (its fresh port reads 0), sound for every
  history and obtained from a retraining without it (`free_deletion_complete`);
* the zero-port reader is exact (`zero_port_exact`), and the lessons it certifies absent are
  exactly the decoys;
* `W*` is undeniable iff the exact-cover CNF `G = gCNF P S y` of `E(S, y)` is unsatisfiable: a
  decoy can never be part of an exact cover of `ind W*`, because its fresh port reads 0. The CNF
  that certifies presence is literally `G`, so the Res(⊕) size bound of `presence_hard_random`
  applies unchanged.

Main results.
1. `D1.witness_decoy` (general): for a witness `W`, lessons `c0` inside `W` and decoys `d` that
   meet `W` and leave it, on `W ::ₘ (c0 + d)` at `t = 1`: `ind W` is lived with `W` as its only
   writer, `W` is undeniable iff `c0` has no exact cover of `W`, and every decoy has a zero port
   that certifies, for every history, that it is not written.
2. `presence_absence_gadget`: the instance on the indicator-gadget curriculum with decoys.
3. `absence_cheap_presence_hard_random`: the combination with `presence_hard_random`.
-/

set_option linter.unusedSectionVars false

namespace D1

open Finset

variable {α : Type*} [DecidableEq α]

theorem load_ind_pos' {W T : Finset α} (h : (T ∩ W).Nonempty) : 1 ≤ load (ind W) T := by
  obtain ⟨p, hp⟩ := h
  have := le_load (g := ind W) (mem_inter.1 hp).1
  simp only [ind, (mem_inter.1 hp).2, ite_true] at this
  exact this

/-- The witness lesson `W` alone lives `ind W` when every other lesson meets `W`. -/
theorem witness_lived' {C : ℕ} (hC : 1 ≤ C) {c0 : Multiset (Finset α)} {W : Finset α}
    (hsub : ∀ T ∈ c0, (T ∩ W).Nonempty) (hW : W.Nonempty) :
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
    have := load_ind_pos' (hsub T hT)
    exact absurd hP.1 (by omega)
  · rw [degenerate_one_iff, ← hcnt]
    intro p; unfold ind; split_ifs <;> omega

/-- Deniability of the witness is exact cover, when every other lesson meets `W`. -/
theorem deniable_witness_iff' {C : ℕ} (hC : 1 ≤ C) {c0 : Multiset (Finset α)} {W : Finset α}
    (hsub : ∀ T ∈ c0, (T ∩ W).Nonempty) :
    Deniable 1 C (W ::ₘ c0) (ind W) W ↔ ∃ S ≤ c0, cnt S = ind W := by
  unfold Deniable
  rw [Multiset.erase_cons_head]
  constructor
  · rintro ⟨S, hL⟩
    obtain ⟨hSc, -, hg, -, -⟩ := (lived_iff hC c0 _ S).1 hL
    exact ⟨S, hSc, hg.symm⟩
  · rintro ⟨S, hSc, hS⟩
    refine ⟨S, (lived_iff hC c0 _ S).2 ⟨hSc, fun T hT => ?_, hS.symm, fun T hT hP => ?_, ?_⟩⟩
    · obtain ⟨p, hp⟩ := hsub T (Multiset.mem_of_le hSc hT)
      exact ⟨p, (mem_inter.1 hp).1⟩
    · have hT' := Multiset.mem_of_le (Multiset.sub_le_self _ _) hT
      have := load_ind_pos' (hsub T hT')
      exact absurd hP.1 (by omega)
    · rw [degenerate_one_iff, hS]
      intro p; unfold ind; split_ifs <;> omega

/-- An exact cover of `ind W` uses only lessons inside `W`. -/
theorem exactCover_sub {S : Multiset (Finset α)} {W : Finset α} (hS : cnt S = ind W) :
    ∀ T ∈ S, T ⊆ W := by
  intro T hT p hp
  have h1 : 1 ≤ cnt S p := by
    unfold cnt
    exact Multiset.card_pos_iff_exists_mem.2 ⟨T, Multiset.mem_filter.2 ⟨hT, hp⟩⟩
  rw [hS] at h1
  by_contra hpW
  simp [ind, hpW] at h1

/-- **Decoys do not change presence.** If every lesson of `d` has a port outside `W`, the exact
covers of `ind W` by `c0 + d` are those by `c0`. -/
theorem exactCover_decoy_iff {c0 d : Multiset (Finset α)} {W : Finset α}
    (hsub : ∀ T ∈ c0, T ⊆ W) (hd : ∀ D ∈ d, ∃ p ∈ D, p ∉ W) :
    (∃ S ≤ c0 + d, cnt S = ind W) ↔ ∃ S ≤ c0, cnt S = ind W := by
  constructor
  · rintro ⟨S, hle, hS⟩
    refine ⟨S, ?_, hS⟩
    have h1 : S.filter (fun T => T ⊆ W) = S := Multiset.filter_eq_self.2 (exactCover_sub hS)
    have h2 : (c0 + d).filter (fun T => T ⊆ W) = c0 := by
      rw [Multiset.filter_add, Multiset.filter_eq_self.2 hsub, Multiset.filter_eq_nil.2, add_zero]
      intro D hD hDW
      obtain ⟨p, hp, hpW⟩ := hd D hD
      exact hpW (hDW hp)
    rw [← h1, ← h2]
    exact Multiset.filter_le_filter _ hle
  · rintro ⟨S, hle, hS⟩
    exact ⟨S, hle.trans (Multiset.le_add_right _ _), hS⟩

/-- **The witness with decoys.** At `t = 1`, cap `C ≥ 1`: let the lessons of `c0` be nonempty and
inside `W`, and let every decoy of `d` meet `W` and have a port outside `W`. On the curriculum
`W ::ₘ (c0 + d)`:
* `ind W` is lived with `W` as its only writer;
* `W` is undeniable iff `c0` has no exact cover of `W` (the decoys never help);
* for every decoy `D`, the retraining without `D` (`W` first) lives `ind W`, and some port `p` of
  `D` outside `W` reads 0 there; for every history whatsoever, reading 0 at `p` certifies that `D`
  is not written (`free_deletion_complete`). -/
theorem witness_decoy {C : ℕ} (hC : 1 ≤ C) {c0 d : Multiset (Finset α)} {W : Finset α}
    (hsub : ∀ T ∈ c0, T ⊆ W ∧ T.Nonempty)
    (hd : ∀ D ∈ d, (D ∩ W).Nonempty ∧ ∃ p ∈ D, p ∉ W) (hW : W.Nonempty) :
    Lived 1 C (W ::ₘ (c0 + d)) (ind W) {W} ∧
      (Undeniable 1 C (W ::ₘ (c0 + d)) (ind W) W ↔ ¬ ∃ S ≤ c0, cnt S = ind W) ∧
      ∀ D ∈ d, Lived 1 C ((W ::ₘ (c0 + d)).erase D) (ind W) {W} ∧
        ∃ p ∈ D, ind W p = 0 ∧
          ∀ h : List (Finset α), (run 1 C 0 h).1 p = ind W p → D ∉ (run 1 C 0 h).2 := by
  have hmeet : ∀ c' ≤ d, ∀ T ∈ c0 + c', (T ∩ W).Nonempty := by
    intro c' hc' T hT
    rcases Multiset.mem_add.1 hT with hT | hT
    · obtain ⟨hTW, p, hp⟩ := hsub T hT
      exact ⟨p, mem_inter.2 ⟨hp, hTW hp⟩⟩
    · exact (hd T (Multiset.mem_of_le hc' hT)).1
  refine ⟨witness_lived' hC (hmeet d le_rfl) hW, ?_, fun D hD => ?_⟩
  · unfold Undeniable
    rw [deniable_witness_iff' hC (hmeet d le_rfl),
      exactCover_decoy_iff (fun T hT => (hsub T hT).1) (fun D hD => (hd D hD).2)]
  · obtain ⟨p, hpD, hpW⟩ := (hd D hD).2
    have hDW : W ≠ D := fun h => hpW (h ▸ hpD)
    have hDc0 : D ∉ c0 := fun h => hpW ((hsub D h).1 hpD)
    have herase : (W ::ₘ (c0 + d)).erase D = W ::ₘ (c0 + d.erase D) := by
      rw [Multiset.erase_cons_tail_of_mem (Multiset.mem_add.2 (Or.inr hD)),
        Multiset.erase_add_right_pos _ hD]
    have hL : Lived 1 C ((W ::ₘ (c0 + d)).erase D) (ind W) {W} := by
      rw [herase]
      exact witness_lived' hC (hmeet _ (Multiset.erase_le D d)) hW
    obtain ⟨-, -, -, h0, hcert⟩ := free_deletion_complete hC hC hL hpD
      (fun U hU => by rw [Multiset.mem_singleton.1 hU]; exact hpW)
    exact ⟨hL, p, hpD, h0, hcert⟩

/-- **The zero-port reader at `ind W` is exact.** For a nonempty lesson `T`, the reading `ind W`
on the ports of `T` certifies, for every history that contains `T` and matches it, that `T` is
not written iff some port of `T` lies outside `W`. -/
theorem ind_reader_exact {C : ℕ} (hC : 1 ≤ C) {W T : Finset α} (hT : T.Nonempty) :
    (∀ h : List (Finset α), T ∈ h → (∀ p ∈ T, (run 1 C 0 h).1 p = ind W p) →
        T ∉ (run 1 C 0 h).2) ↔ ∃ p ∈ T, p ∉ W := by
  rw [zero_port_exact hC hT (r := ind W) (fun p _ => by
    unfold ind; split_ifs <;> omega)]
  constructor
  · rintro ⟨p, hp, h0⟩; exact ⟨p, hp, fun hpW => by simp [ind, hpW] at h0⟩
  · rintro ⟨p, hp, hpW⟩; exact ⟨p, hp, by simp [ind, hpW]⟩

end D1

namespace PresenceHard

open Finset HardHalf PCLower

variable {k n m : ℕ} {P : (Fin k → Bool) → Bool} {y : Fin m → Bool}

/-! ## Covers through an embedding of the ports -/

section Emb

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem cnt_map_emb (e : α ↪ β) (u : Multiset (Finset α)) (p : α) :
    D1.cnt (u.map (Finset.map e)) (e p) = D1.cnt u p := by
  unfold D1.cnt
  rw [Multiset.filter_map, Multiset.card_map]
  simp only [Function.comp_def, Finset.mem_map' e]

theorem cnt_map_emb_out (e : α ↪ β) (u : Multiset (Finset α)) {q : β} (hq : ∀ p, e p ≠ q) :
    D1.cnt (u.map (Finset.map e)) q = 0 := by
  rw [D1.cnt_eq_zero_iff]
  intro U hU hqU
  obtain ⟨T, -, rfl⟩ := Multiset.mem_map.1 hU
  obtain ⟨p, -, hp⟩ := Finset.mem_map.1 hqU
  exact hq p hp

/-- Exact covers are invariant under an embedding of the ports. -/
theorem exactCover_map_iff (e : α ↪ β) (c0 : Multiset (Finset α)) (W : Finset α) :
    (∃ S ≤ c0.map (Finset.map e), D1.cnt S = D1.ind (W.map e)) ↔
      ∃ S ≤ c0, D1.cnt S = D1.ind W := by
  constructor
  · rintro ⟨S, hle, hS⟩
    obtain ⟨u, hu, rfl⟩ := le_map_exists _ _ hle
    refine ⟨u, hu, funext fun p => ?_⟩
    have := congrFun hS (e p)
    rw [cnt_map_emb] at this
    rw [this]
    simp [D1.ind]
  · rintro ⟨u, hu, hS⟩
    refine ⟨u.map (Finset.map e), Multiset.map_le_map hu, funext fun q => ?_⟩
    by_cases hq : ∃ p, e p = q
    · obtain ⟨p, rfl⟩ := hq
      rw [cnt_map_emb, hS]
      simp [D1.ind]
    · push Not at hq
      rw [cnt_map_emb_out e u hq]
      have hqW : q ∉ W.map e := fun hqW => by
        obtain ⟨p, -, hp⟩ := Finset.mem_map.1 hqW
        exact hq p hp
      simp [D1.ind, hqW]

end Emb

/-! ## The gadget with decoys -/

/-- Ports of the extended curriculum: the gadget ports and `r` fresh ports `⊥_i` (`inr i`). -/
abbrev PortX (k n m r : ℕ) := Port k n m ⊕ Fin r

/-- Decidable equality of port sets (stated explicitly: default instance search exceeds its size
limit on this nested sum). -/
instance (k n m r : ℕ) : DecidableEq (Finset (PortX k n m r)) := Finset.decidableEq

/-- The full-port lesson `W*` on the gadget ports (the fresh ports are not in it). -/
def WstarX (r : ℕ) : Finset (PortX k n m r) := (Wstar : Finset (Port k n m)).map Function.Embedding.inl

/-- The decoy `L ∪ {⊥_i}`: the gadget lesson `L` extended by the fresh port `⊥_i`. -/
def decoy (S : WiringK k n m) (L : Les n P y) {r : ℕ} (i : Fin r) : Finset (PortX k n m r) :=
  insert (Sum.inr i) ((lessonSet S L).map Function.Embedding.inl)

variable (P) in
/-- All decoys `L ∪ {⊥_i}`, for every lesson `L` of `E(S, y)` and every fresh port `i`. -/
def decoys (S : WiringK k n m) (y : Fin m → Bool) (r : ℕ) : Multiset (Finset (PortX k n m r)) :=
  (univ : Finset (Les n P y × Fin r)).val.map fun q => decoy S q.1 q.2

variable (P) in
/-- The extended curriculum `E(S, y)` on the extended ports, plus the decoys. -/
def currX (S : WiringK k n m) (y : Fin m → Bool) (r : ℕ) : Multiset (Finset (PortX k n m r)) :=
  (curr P S y).map (Finset.map Function.Embedding.inl) + decoys P S y r

theorem lessonSet_nonempty (S : WiringK k n m) (L : Les n P y) : (lessonSet S L).Nonempty := by
  rcases L with ⟨v, c⟩ | q
  · exact ⟨.inl v, by simp [lessonSet, lmem]⟩
  · exact ⟨.inr (.inl q.1.1), by simp [lessonSet, lmem]⟩

theorem mem_decoys {S : WiringK k n m} {r : ℕ} {T : Finset (PortX k n m r)} :
    T ∈ decoys P S y r ↔ ∃ (L : Les n P y) (i : Fin r), T = decoy S L i := by
  simp only [decoys, Multiset.mem_map, Finset.mem_val, mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨L, i, rfl⟩; exact ⟨L, i, rfl⟩
  · rintro ⟨L, i, rfl⟩; exact ⟨L, i, rfl⟩

theorem decoy_props (S : WiringK k n m) (L : Les n P y) {r : ℕ} (i : Fin r) :
    (decoy S L i ∩ WstarX r).Nonempty ∧ Sum.inr i ∈ decoy S L i ∧ Sum.inr i ∉ WstarX (k := k) (n := n) (m := m) r := by
  obtain ⟨p, hp⟩ := lessonSet_nonempty S L
  refine ⟨⟨Sum.inl p, ?_⟩, mem_insert_self _ _, ?_⟩
  · simp [decoy, WstarX, Wstar, hp]
  · simp [WstarX]

theorem mem_WstarX_iff {r : ℕ} (q : PortX k n m r) : q ∈ WstarX r ↔ q.isLeft := by
  rcases q with p | i <;> simp [WstarX, Wstar]

theorem currX_split (S : WiringK k n m) (r : ℕ) :
    (∀ T ∈ (curr P S y).map (Finset.map Function.Embedding.inl),
        T ⊆ WstarX (k := k) (n := n) (m := m) r ∧ T.Nonempty) ∧
      ∀ D ∈ decoys P S y r, (D ∩ WstarX r).Nonempty ∧ ∃ p ∈ D, p ∉ WstarX r := by
  constructor
  · intro T hT
    obtain ⟨U, hU, rfl⟩ := Multiset.mem_map.1 hT
    obtain ⟨-, hne⟩ := curr_sub S U hU
    refine ⟨fun q hq => ?_, hne.map⟩
    obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 hq
    simp [WstarX, Wstar]
  · intro D hD
    obtain ⟨L, i, rfl⟩ := mem_decoys.1 hD
    obtain ⟨h1, h2, h3⟩ := decoy_props S L i
    exact ⟨h1, _, h2, h3⟩

/-- **Absence and presence in one published state (any wiring).** For the guarded learner at
`t = 1`, any cap `C ≥ 1`, on the curriculum `W* ::ₘ (E(S, y) + decoys)` with `r` fresh ports:
1. the published state `ind W*` (fresh ports at 0) is lived with `W*` as its only writer;
2. `W*` is undeniable iff `G = gCNF P S y` is unsatisfiable iff `P(x_{S j}) = y j` has no
   solution;
3. every decoy `L ∪ {⊥_i}` is in the curriculum; the retraining without it lives the same state;
   its fresh port `⊥_i` reads 0; and for every history, reading 0 at `⊥_i` certifies that the decoy
   is not written;
4. the zero-port reader is exact: for each lesson `T` of the curriculum, the reading `ind W*` on
   `T` certifies absence over all histories containing `T` iff `T` has a zero port, and the
   lessons with a zero port are exactly the decoys. -/
theorem presence_absence_gadget (hn : 0 < n) {C : ℕ} (hC : 1 ≤ C) (S : WiringK k n m) (r : ℕ) :
    D1.Lived 1 C (WstarX r ::ₘ currX P S y r) (D1.ind (WstarX r)) {WstarX r} ∧
      (D1.Undeniable 1 C (WstarX r ::ₘ currX P S y r) (D1.ind (WstarX r)) (WstarX r) ↔
        ¬ ∃ β : Fin (gN n P y) → Bool, ∀ Cl ∈ gCNF P S y, Cl.Sat β) ∧
      (D1.Undeniable 1 C (WstarX r ::ₘ currX P S y r) (D1.ind (WstarX r)) (WstarX r) ↔
        ¬ ∃ x : Fin n → Bool, ∀ j, P (fun i => x (S j i)) = y j) ∧
      (∀ (L : Les n P y) (i : Fin r), decoy S L i ∈ currX P S y r ∧
        D1.Lived 1 C ((WstarX r ::ₘ currX P S y r : Multiset (Finset (PortX k n m r))).erase
          (decoy S L i)) (D1.ind (WstarX r))
          {WstarX r} ∧
        (Sum.inr i : PortX k n m r) ∈ decoy S L i ∧
        D1.ind (WstarX (k := k) (n := n) (m := m) r) (Sum.inr i) = 0 ∧
        ∀ h : List (Finset (PortX k n m r)),
          (D1.run 1 C 0 h).1 (Sum.inr i) = 0 → decoy S L i ∉ (D1.run 1 C 0 h).2) ∧
      (∀ T ∈ WstarX r ::ₘ currX P S y r,
        ((∀ h : List (Finset (PortX k n m r)), T ∈ h →
            (∀ p ∈ T, (D1.run 1 C 0 h).1 p = D1.ind (WstarX r) p) → T ∉ (D1.run 1 C 0 h).2) ↔
          ∃ p ∈ T, D1.ind (WstarX r) p = 0) ∧
        ((∃ p ∈ T, D1.ind (WstarX r) p = 0) ↔ ∃ (L : Les n P y) (i : Fin r), T = decoy S L i)) := by
  obtain ⟨hc0, hd⟩ := currX_split (P := P) (y := y) S r
  have hW : (WstarX (k := k) (n := n) (m := m) r).Nonempty :=
    ⟨Sum.inl (.inl ⟨0, hn⟩), by simp [WstarX, Wstar]⟩
  obtain ⟨hL, hU, hdel⟩ := D1.witness_decoy hC hc0 hd hW
  have hU' : D1.Undeniable 1 C (WstarX r ::ₘ currX P S y r) (D1.ind (WstarX r)) (WstarX r) ↔
      ¬ ∃ T ≤ curr P S y, D1.cnt T = D1.ind (Wstar : Finset (Port k n m)) := by
    rw [currX, hU, WstarX, exactCover_map_iff]
  have hzero : ∀ T : Finset (PortX k n m r), (∃ p ∈ T, D1.ind (WstarX r) p = 0) ↔
      ∃ p ∈ T, p ∉ WstarX r := fun T => by
    constructor
    · rintro ⟨p, hp, h0⟩; exact ⟨p, hp, fun hpW => by simp [D1.ind, hpW] at h0⟩
    · rintro ⟨p, hp, hpW⟩; exact ⟨p, hp, by simp [D1.ind, hpW]⟩
  refine ⟨hL, ?_, ?_, fun L i => ?_, fun T hT => ⟨?_, ?_⟩⟩
  · rw [hU', exactCover_iff, gCNF_sat_iff]
  · rw [hU', exactCover_iff, exact_iff_sat]
  · have hD : decoy S L i ∈ decoys P S y r := mem_decoys.2 ⟨L, i, rfl⟩
    obtain ⟨-, h2, h3⟩ := decoy_props S L i
    obtain ⟨hL', -⟩ := hdel _ hD
    have h0 : D1.ind (WstarX (k := k) (n := n) (m := m) r) (Sum.inr i) = 0 := by
      simp [D1.ind, h3]
    refine ⟨Multiset.mem_add.2 (Or.inr hD), hL', h2, h0, fun h hread => ?_⟩
    exact D1.not_written_of_zero hC h h2 hread
  · have hne : T.Nonempty := by
      rcases Multiset.mem_cons.1 hT with rfl | hT
      · exact hW
      rcases Multiset.mem_add.1 hT with hT | hT
      · exact (hc0 T hT).2
      · obtain ⟨p, hp⟩ := (hd T hT).1; exact ⟨p, (mem_inter.1 hp).1⟩
    rw [D1.ind_reader_exact hC hne, hzero]
  · rw [hzero]
    constructor
    · rintro ⟨p, hp, hpW⟩
      rcases Multiset.mem_cons.1 hT with rfl | hT
      · exact absurd hp hpW
      rcases Multiset.mem_add.1 hT with hT | hT
      · exact absurd ((hc0 T hT).1 hp) hpW
      · exact mem_decoys.1 hT
    · rintro ⟨L, i, rfl⟩
      obtain ⟨-, h2, h3⟩ := decoy_props S L i
      exact ⟨_, h2, h3⟩

open Classical in
/-- **Theorem (absence is cheap, presence is hard, in one published state).** Let `m ≤ Δn`,
`Δ ≥ 1`, `n ≥ 46080MΛ`, and let `r` be any number of fresh ports. All but a
`(128K⁴ + 144MΛ)/n` fraction of the `maj5` wirings `S` satisfy, for every target `y` and every cap
`C ≥ 1` of the guarded `t = 1` learner on the curriculum `W* ::ₘ (E(S, y) + decoys)`, in the
published state `ind W*`:
* the state is lived with `W*` as its only writer;
* *absence is cheap*: every decoy `L ∪ {⊥_i}` has the one-port certificate "`⊥_i` reads 0",
  sound for every history, and the retraining without the decoy reaches the same state;
* *presence is hard*: `W*` is undeniable iff `maj5(x_{S j}) = y j` has no solution, and every
  Res(⊕) refutation of `G` (a proof that `W*` is undeniable) has at least
  `exp(⌊⌊n/(72MΛ)⌋/5⌋² / (2048(2n + 16m)))` lines. -/
theorem absence_cheap_presence_hard_random {Δ : ℝ} (hΔ : 1 ≤ Δ) (hm : (m : ℝ) ≤ Δ * n)
    (hn : 46080 * Mc Δ * Lc Δ ≤ n) (r : ℕ) :
    ((univ.filter fun S : Wiring n m => ¬ ∀ (y : Fin m → Bool) (C : ℕ), 1 ≤ C →
        D1.Lived 1 C (WstarX r ::ₘ currX maj5 S y r) (D1.ind (WstarX r)) {WstarX r} ∧
        (∀ (L : Les n maj5 y) (i : Fin r), decoy S L i ∈ currX maj5 S y r ∧
          D1.Lived 1 C ((WstarX r ::ₘ currX maj5 S y r : Multiset (Finset (PortX 5 n m r))).erase
            (decoy S L i)) (D1.ind (WstarX r)) {WstarX r} ∧
          (Sum.inr i : PortX 5 n m r) ∈ decoy S L i ∧
          D1.ind (WstarX (k := 5) (n := n) (m := m) r) (Sum.inr i) = 0 ∧
          ∀ h : List (Finset (PortX 5 n m r)),
            (D1.run 1 C 0 h).1 (Sum.inr i) = 0 → decoy S L i ∉ (D1.run 1 C 0 h).2) ∧
        (D1.Undeniable 1 C (WstarX r ::ₘ currX maj5 S y r) (D1.ind (WstarX r)) (WstarX r) ↔
          ¬ ∃ x : Fin n → Bool, ∀ j, maj5 (fun i => x (S j i)) = y j) ∧
        ∀ l : List (LinClause (gN n maj5 y)), ResLin (gCNF maj5 S y) l →
          (∅ : LinClause (gN n maj5 y)) ∈ l →
            Real.exp ((((n / (72 * Mc Δ * Lc Δ)) / 5 : ℕ) : ℝ) ^ 2 / (2048 * (2 * n + 16 * m))) ≤
              l.length).card : ℝ) ≤
      (128 * Kc Δ ^ 4 + 144 * Mc Δ * Lc Δ) / n * Fintype.card (Wiring n m) := by
  have hn0 : 0 < n := by
    have hM : 0 < Mc Δ := by
      have hK1 := one_le_Kc hΔ
      have : (1 : ℝ) ≤ Mc Δ := by
        have : 64 * Kc Δ ^ 4 ≤ (Mc Δ : ℝ) := Nat.le_ceil _
        nlinarith [one_le_pow₀ (n := 4) hK1]
      exact_mod_cast (show (0 : ℝ) < Mc Δ by linarith)
    have hΛ : 0 < Lc Δ := by simp [Lc]
    have : 0 < 46080 * Mc Δ * Lc Δ := by positivity
    omega
  refine le_trans (Nat.cast_le.2 (card_le_card ?_)) (presence_hard_random hΔ hm hn)
  intro S hS
  simp only [mem_filter, mem_univ, true_and] at hS ⊢
  intro h
  apply hS
  intro y C hC
  obtain ⟨h1, -, h3, h4, -⟩ := presence_absence_gadget (P := maj5) (y := y) hn0 hC S r
  exact ⟨h1, h4, h3, h y⟩

end PresenceHard
