import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Multiset.Basic

/-! # D1 in Lean: the lived order of a guarded learner is a degeneracy order

Standalone combinatorial model of the guarded rule with dose 1, threshold `t` and cap `C`
(rule `a`, `c`, `x` of `dichotomy/order-collapse/`).

* ports: any type `α` with decidable equality; a state is `g : α → ℕ`;
* lessons: `Finset α`; a curriculum is a multiset of lessons, a history is an order of it;
* a lesson `T` writes iff `∑_{p ∈ T} g p < t` and some port of `T` is below `C`;
  a write adds one dose to every port of `T`, capped at `C`.

The writer set `S` is a multiset of lessons. Its co-port multigraph has one vertex per writer
and `|T ∩ U|` parallel edges between `T` and `U`; the degree of `T` is
`load (cnt (S.erase T)) T` (`load_cnt_eq`).

Main results (for `t ≤ C`)
1. `lived_iff`     : `(c, g, S)` is a lived history iff `g` counts the writers of `S`, the
                      writers are nonempty curriculum lessons, every non-writer is a no-op at
                      `g`, and the co-port multigraph of `S` is `(t - 1)`-degenerate.
2. `peel_exact`    : greedy peeling decides degeneracy: removing any writer of degree `< t`
                      changes nothing.
3. `degenerate_one_iff` : at `t = 1`, degeneracy is the per-port bound `cnt S p ≤ 1`,
                      so the order condition collapses to a per-port constraint (order collapse,
                      as in `Plurality.lean`).
-/

namespace D1

open Finset

variable {α : Type*} [DecidableEq α]

/-- Number of writers of `S` through port `p`. -/
def cnt (S : Multiset (Finset α)) (p : α) : ℕ := (S.filter (fun T => p ∈ T)).card

/-- Summed state of the ports of lesson `T`. -/
def load (g : α → ℕ) (T : Finset α) : ℕ := ∑ p ∈ T, g p

/-- The guard: lesson `T` writes at state `g`. -/
def Passes (t C : ℕ) (g : α → ℕ) (T : Finset α) : Prop := load g T < t ∧ ∃ p ∈ T, g p < C

instance (t C : ℕ) (g : α → ℕ) (T : Finset α) : Decidable (Passes t C g T) := by
  unfold Passes; infer_instance

/-- One whole dose on every port of `T`, capped at `C`. -/
def write (C : ℕ) (g : α → ℕ) (T : Finset α) : α → ℕ :=
  fun p => if p ∈ T then min C (g p + 1) else g p

/-- Run a history from state `g`: final state and the multiset of writers. -/
def run (t C : ℕ) : (α → ℕ) → List (Finset α) → (α → ℕ) × Multiset (Finset α)
  | g, [] => (g, 0)
  | g, T :: h =>
    if Passes t C g T then
      ((run t C (write C g T) h).1, T ::ₘ (run t C (write C g T) h).2)
    else run t C g h

/-- `(c, g, S)` is lived: some order of the curriculum `c`, run from the empty state, ends in
state `g` with writer set `S`. -/
def Lived (t C : ℕ) (c : Multiset (Finset α)) (g : α → ℕ) (S : Multiset (Finset α)) : Prop :=
  ∃ h : List (Finset α), (h : Multiset (Finset α)) = c ∧ run t C 0 h = (g, S)

/-- `(t - 1)`-degeneracy of the co-port multigraph: every nonempty sub-family has a member of
degree `< t` inside it. -/
def Degenerate (t : ℕ) (S : Multiset (Finset α)) : Prop :=
  ∀ S' ≤ S, S' ≠ 0 → ∃ T ∈ S', load (cnt (S'.erase T)) T < t

/-- A write order: each writer passes the guard at the state left by the writers before it. -/
def ValidOrder (t C : ℕ) : Multiset (Finset α) → List (Finset α) → Prop
  | _, [] => True
  | A, T :: l => Passes t C (cnt A) T ∧ ValidOrder t C (T ::ₘ A) l

/-! ## Counting -/

theorem cnt_zero : cnt (0 : Multiset (Finset α)) = 0 := by
  funext p; simp [cnt]

theorem cnt_cons (T : Finset α) (S : Multiset (Finset α)) (p : α) :
    cnt (T ::ₘ S) p = cnt S p + if p ∈ T then 1 else 0 := by
  unfold cnt
  by_cases h : p ∈ T
  · simp [h]
  · simp [h]

theorem cnt_mono {S S' : Multiset (Finset α)} (h : S ≤ S') (p : α) : cnt S p ≤ cnt S' p :=
  Multiset.card_le_card (Multiset.filter_le_filter _ h)

omit [DecidableEq α] in
theorem load_mono {g g' : α → ℕ} (h : ∀ p, g p ≤ g' p) (T : Finset α) :
    load g T ≤ load g' T :=
  Finset.sum_le_sum fun p _ => h p

omit [DecidableEq α] in
theorem le_load {g : α → ℕ} {T : Finset α} {p : α} (hp : p ∈ T) : g p ≤ load g T :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp

/-- The degree of `T` in the co-port multigraph: `∑_{U ∈ M} |T ∩ U|`. -/
theorem load_cnt_eq (T : Finset α) (M : Multiset (Finset α)) :
    load (cnt M) T = (M.map fun U => (T ∩ U).card).sum := by
  induction M using Multiset.induction_on with
  | empty => simp [load, cnt_zero]
  | cons U M ih =>
    have h1 : load (cnt (U ::ₘ M)) T = load (cnt M) T + ∑ p ∈ T, (if p ∈ U then 1 else 0) := by
      unfold load; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => cnt_cons U M p
    have h2 : ∑ p ∈ T, (if p ∈ U then 1 else 0) = (T ∩ U).card := by
      rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
    rw [h1, ih, Multiset.map_cons, Multiset.sum_cons, h2, add_comm]

/-! ## Monotonicity of the guard -/

omit [DecidableEq α] in
theorem not_passes_mono {t C : ℕ} {g g' : α → ℕ} {T : Finset α} (h : ∀ p, g p ≤ g' p)
    (hb : ¬ Passes t C g T) : ¬ Passes t C g' T := by
  rintro ⟨h1, p, hp, h2⟩
  exact hb ⟨lt_of_le_of_lt (load_mono h T) h1, p, hp, lt_of_le_of_lt (h p) h2⟩

/-- Below the cap, a passing write is exactly one more writer. -/
theorem write_cnt {t C : ℕ} (htC : t ≤ C) {A : Multiset (Finset α)} {T : Finset α}
    (hP : Passes t C (cnt A) T) : write C (cnt A) T = cnt (T ::ₘ A) := by
  funext p
  unfold write
  rw [cnt_cons]
  by_cases hp : p ∈ T
  · have : cnt A p + 1 ≤ C := by
      have h1 := le_load (g := cnt A) hp
      have h2 := hP.1
      omega
    simp [hp, Nat.min_eq_right this]
  · simp [hp]

/-! ## Multiset facts -/

theorem le_cons_split {S' A : Multiset (Finset α)} {T : Finset α} (h : S' ≤ T ::ₘ A)
    (hn : ¬ S' ≤ A) : T ∈ S' ∧ S'.erase T ≤ A := by
  rw [Multiset.le_iff_count] at h
  have hT : T ∈ S' := by
    by_contra hT
    apply hn
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x = T
    · subst hx; simp [Multiset.count_eq_zero.2 hT]
    · have := h x; rwa [Multiset.count_cons_of_ne hx] at this
  refine ⟨hT, ?_⟩
  rw [Multiset.le_iff_count]
  intro x
  by_cases hx : x = T
  · subst hx
    have := h x
    rw [Multiset.count_erase_self]
    rw [Multiset.count_cons_self] at this
    omega
  · rw [Multiset.count_erase_of_ne hx]
    have := h x; rwa [Multiset.count_cons_of_ne hx] at this

/-! ## Write orders -/

theorem validOrder_append (t C : ℕ) (T : Finset α) :
    ∀ (A : Multiset (Finset α)) (l : List (Finset α)),
      ValidOrder t C A (l ++ [T]) ↔ ValidOrder t C A l ∧ Passes t C (cnt (A + (l : Multiset (Finset α)))) T
  | A, [] => by simp [ValidOrder]
  | A, U :: l => by
    have hA : A + ((U :: l : List (Finset α)) : Multiset (Finset α)) = (U ::ₘ A) + l := by
      rw [← Multiset.cons_coe, Multiset.add_cons, Multiset.cons_add]
    simp only [List.cons_append, ValidOrder, validOrder_append t C T (U ::ₘ A) l, hA, and_assoc]

theorem validOrder_nonempty {t C : ℕ} :
    ∀ {A : Multiset (Finset α)} {l : List (Finset α)}, ValidOrder t C A l → ∀ T ∈ l, T.Nonempty
  | _, [], _ => by simp
  | _, U :: l, ⟨⟨_, p, hp, _⟩, hl⟩ => by
    intro T hT
    rcases List.mem_cons.1 hT with rfl | hT
    · exact ⟨p, hp⟩
    · exact validOrder_nonempty hl T hT

/-- In a write order, the last member of any sub-family that is not already before the order
has degree `< t` inside that sub-family. -/
theorem validOrder_degenerate {t C : ℕ} :
    ∀ {A : Multiset (Finset α)} {l : List (Finset α)}, ValidOrder t C A l →
      ∀ S' ≤ A + (l : Multiset (Finset α)), ¬ S' ≤ A → ∃ T ∈ S', load (cnt (S'.erase T)) T < t
  | A, [], _ => by
    intro S' h hn; simp at h; exact absurd h hn
  | A, U :: l, ⟨hU, hl⟩ => by
    intro S' h hn
    have hA : A + ((U :: l : List (Finset α)) : Multiset (Finset α)) = (U ::ₘ A) + l := by
      rw [← Multiset.cons_coe, Multiset.add_cons, Multiset.cons_add]
    rw [hA] at h
    by_cases hS : S' ≤ U ::ₘ A
    · obtain ⟨hmem, hle⟩ := le_cons_split hS hn
      exact ⟨U, hmem, lt_of_le_of_lt (load_mono (cnt_mono hle) U) hU.1⟩
    · exact validOrder_degenerate hl S' h hS

/-! ## Running a history -/

theorem run_blocked (t C : ℕ) (g : α → ℕ) :
    ∀ m : List (Finset α), (∀ T ∈ m, ¬ Passes t C g T) → run t C g m = (g, 0)
  | [], _ => rfl
  | T :: m, h => by
    rw [run, ite_eq_right (h T (List.mem_cons_self ..))]
    exact run_blocked t C g m fun U hU => h U (List.mem_cons_of_mem _ hU)

theorem run_valid {t C : ℕ} (htC : t ≤ C) (m : List (Finset α)) :
    ∀ (A : Multiset (Finset α)) (l : List (Finset α)), ValidOrder t C A l →
      run t C (cnt A) (l ++ m) =
        ((run t C (cnt (A + (l : Multiset (Finset α)))) m).1,
          (l : Multiset (Finset α)) + (run t C (cnt (A + (l : Multiset (Finset α)))) m).2)
  | A, [], _ => by simp
  | A, U :: l, ⟨hU, hl⟩ => by
    have hA : A + ((U :: l : List (Finset α)) : Multiset (Finset α)) = (U ::ₘ A) + l := by
      rw [← Multiset.cons_coe, Multiset.add_cons, Multiset.cons_add]
    rw [List.cons_append, run, ite_eq_left hU, write_cnt htC hU, run_valid htC m (U ::ₘ A) l hl, hA]
    simp [Multiset.cons_add, ← Multiset.cons_coe]

/-- Everything a run produces, from any state that counts writers. -/
theorem run_spec {t C : ℕ} (htC : t ≤ C) :
    ∀ (A : Multiset (Finset α)) (h : List (Finset α)),
      (run t C (cnt A) h).1 = cnt (A + (run t C (cnt A) h).2) ∧
      (run t C (cnt A) h).2 ≤ h ∧
      (∀ T ∈ (h : Multiset (Finset α)) - (run t C (cnt A) h).2,
        ¬ Passes t C (run t C (cnt A) h).1 T) ∧
      ∃ l : List (Finset α), (l : Multiset (Finset α)) = (run t C (cnt A) h).2 ∧
        ValidOrder t C A l
  | A, [] => by
    refine ⟨by simp [run], by simp [run], by simp [run], [], by simp [run], trivial⟩
  | A, T :: h => by
    by_cases hP : Passes t C (cnt A) T
    · have hr : run t C (cnt A) (T :: h) =
          ((run t C (cnt (T ::ₘ A)) h).1, T ::ₘ (run t C (cnt (T ::ₘ A)) h).2) := by
        rw [run, ite_eq_left hP, write_cnt htC hP]
      obtain ⟨e1, e2, e3, l, el, vl⟩ := run_spec htC (T ::ₘ A) h
      rw [hr]
      refine ⟨?_, ?_, ?_, T :: l, ?_, hP, vl⟩
      · simp only [e1, Multiset.cons_add, Multiset.add_cons]
      · rw [← Multiset.cons_coe]; exact Multiset.cons_le_cons T e2
      · rw [← Multiset.cons_coe, Multiset.sub_cons, Multiset.erase_cons_head]; exact e3
      · rw [← Multiset.cons_coe, el]
    · have hr : run t C (cnt A) (T :: h) = run t C (cnt A) h := by rw [run, ite_eq_right hP]
      obtain ⟨e1, e2, e3, l, el, vl⟩ := run_spec htC A h
      rw [hr]
      refine ⟨e1, ?_, ?_, l, el, vl⟩
      · rw [← Multiset.cons_coe]; exact e2.trans (Multiset.le_cons_self _ T)
      · rw [← Multiset.cons_coe, Multiset.cons_sub_of_le _ e2]
        intro U hU
        rcases Multiset.mem_cons.1 hU with rfl | hU
        · refine not_passes_mono (fun p => ?_) hP
          rw [e1]; exact cnt_mono (Multiset.le_add_right _ _) p
        · exact e3 U hU

/-- A degenerate family of nonempty lessons has a write order. -/
theorem degenerate_order {t C : ℕ} (htC : t ≤ C) :
    ∀ (n : ℕ) (S : Multiset (Finset α)), Multiset.card S = n → Degenerate t S →
      (∀ T ∈ S, T.Nonempty) → ∃ l : List (Finset α), (l : Multiset (Finset α)) = S ∧
        ValidOrder t C 0 l
  | 0, S, hc, _, _ => ⟨[], by simpa using (Multiset.card_eq_zero.1 hc).symm, trivial⟩
  | n + 1, S, hc, hD, hne => by
    have hS0 : S ≠ 0 := by rintro rfl; simp at hc
    obtain ⟨T, hT, hload⟩ := hD S le_rfl hS0
    have hc' : Multiset.card (S.erase T) = n := by
      rw [Multiset.card_erase_of_mem hT, hc]; rfl
    have hD' : Degenerate t (S.erase T) :=
      fun S' hS' h0 => hD S' (hS'.trans (Multiset.erase_le T S)) h0
    obtain ⟨l, hl, vl⟩ := degenerate_order htC n (S.erase T) hc' hD'
      (fun U hU => hne U (Multiset.mem_of_mem_erase hU))
    refine ⟨l ++ [T], ?_, ?_⟩
    · rw [← Multiset.coe_add, hl, Multiset.coe_singleton, ← Multiset.cons_erase hT,
        Multiset.erase_cons_head, Multiset.add_comm, Multiset.singleton_add]
    · rw [validOrder_append]
      refine ⟨vl, ?_, ?_⟩
      · simpa [hl] using hload
      · obtain ⟨p, hp⟩ := hne T hT
        refine ⟨p, hp, ?_⟩
        have := le_load (g := cnt (0 + (l : Multiset (Finset α)))) hp
        have h2 : load (cnt (0 + (l : Multiset (Finset α)))) T < t := by simpa [hl] using hload
        omega

/-! ## Main theorem -/

/-- **D1 (order = degeneracy).** For dose 1 and `t ≤ C`, a writer set `S` and a state `g` are
produced by some order of the curriculum `c` iff
1. `S` is a sub-family of `c` made of nonempty lessons,
2. `g` counts the writers of `S` on every port,
3. every non-writer is a no-op at `g`,
4. the co-port multigraph of `S` is `(t - 1)`-degenerate. -/
theorem lived_iff {t C : ℕ} (htC : t ≤ C) (c : Multiset (Finset α)) (g : α → ℕ)
    (S : Multiset (Finset α)) :
    Lived t C c g S ↔
      S ≤ c ∧ (∀ T ∈ S, T.Nonempty) ∧ g = cnt S ∧ (∀ T ∈ c - S, ¬ Passes t C g T) ∧
        Degenerate t S := by
  constructor
  · rintro ⟨h, rfl, hr⟩
    obtain ⟨e1, e2, e3, l, el, vl⟩ := run_spec htC 0 h
    rw [cnt_zero, hr] at e1 e2 e3 el
    dsimp only at e1 e2 e3 el
    simp only [Multiset.zero_add] at e1
    refine ⟨e2, ?_, e1, e3, ?_⟩
    · intro T hT; rw [← el] at hT; exact validOrder_nonempty vl T hT
    · intro S' hS' h0
      refine validOrder_degenerate vl S' ?_ ?_
      · rw [Multiset.zero_add, el]; exact hS'
      · intro h'; exact h0 (Multiset.le_zero.1 h')
  · rintro ⟨hSc, hne, rfl, hb, hD⟩
    obtain ⟨l, hl, vl⟩ := degenerate_order htC _ S rfl hD hne
    refine ⟨l ++ (c - S).toList, ?_, ?_⟩
    · rw [← Multiset.coe_add, Multiset.coe_toList, hl, add_tsub_cancel_of_le hSc]
    · have := run_valid htC (c - S).toList 0 l vl
      rw [cnt_zero] at this
      rw [this, Multiset.zero_add, hl,
        run_blocked t C (cnt S) _ (fun T hT => hb T (Multiset.mem_toList.1 hT))]
      simp

/-! ## Greedy peeling, and order collapse at t = 1 -/

/-- **Greedy peeling is exact.** Removing any writer of degree `< t` preserves degeneracy, so
peeling in any order decides it. -/
theorem peel_exact {t : ℕ} {S : Multiset (Finset α)} {T : Finset α} (hT : T ∈ S)
    (hlow : load (cnt (S.erase T)) T < t) : Degenerate t S ↔ Degenerate t (S.erase T) := by
  constructor
  · exact fun hD S' hS' h0 => hD S' (hS'.trans (Multiset.erase_le T S)) h0
  · intro hD S' hS' h0
    by_cases hle : S' ≤ S.erase T
    · exact hD S' hle h0
    · have hS'' : S' ≤ T ::ₘ S.erase T := by rwa [Multiset.cons_erase hT]
      obtain ⟨hmem, hsub⟩ := le_cons_split hS'' hle
      exact ⟨T, hmem, lt_of_le_of_lt (load_mono (cnt_mono hsub) T) hlow⟩

/-- **Order collapse at t = 1.** `0`-degeneracy is the per-port constraint "at most one writer
per port": the lived order adds nothing beyond the counts. -/
theorem degenerate_one_iff (S : Multiset (Finset α)) :
    Degenerate 1 S ↔ ∀ p, cnt S p ≤ 1 := by
  constructor
  · intro hD p
    by_contra hp
    rw [not_le] at hp
    set S' := S.filter (fun T => p ∈ T) with hS'
    have hcS : cnt S' p = cnt S p := by
      simp only [cnt, hS', Multiset.filter_filter, and_self]
    have h0 : S' ≠ 0 := by
      intro h; rw [h, cnt_zero] at hcS; simp at hcS; omega
    obtain ⟨T, hT, hl⟩ := hD S' (Multiset.filter_le _ S) h0
    have hpT : p ∈ T := (Multiset.mem_filter.1 hT).2
    have hc : cnt S' p = cnt (S'.erase T) p + 1 := by
      conv_lhs => rw [← Multiset.cons_erase hT]
      rw [cnt_cons, ite_eq_left hpT]
    have := le_load (g := cnt (S'.erase T)) hpT
    omega
  · intro h S' hS' h0
    obtain ⟨T, hT⟩ := Multiset.exists_mem_of_ne_zero h0
    refine ⟨T, hT, ?_⟩
    have : load (cnt (S'.erase T)) T = 0 := by
      unfold load
      refine Finset.sum_eq_zero fun p hp => ?_
      have h1 : cnt (T ::ₘ S'.erase T) p ≤ 1 := by
        rw [Multiset.cons_erase hT]; exact (cnt_mono hS' p).trans (h p)
      rw [cnt_cons, ite_eq_left hp] at h1
      omega
    omega

end D1
