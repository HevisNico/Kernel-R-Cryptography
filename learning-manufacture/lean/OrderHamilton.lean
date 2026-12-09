import OrderDegeneracy
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

/-! # A2: with 2-port lessons, the lived order alone makes the past NP-hard to recover

Model of `OrderDegeneracy.lean` (dose 1), with threshold `t = 2`, any cap `C ≥ 2`, and lessons of
two ports, i.e. the curriculum is the edge set of a simple graph on the ports.

The per-port constraint of this rule is "port `p` has exactly `g p` writers", an exact degree
factor, which is polynomial (Cornuéjols' general factor with gaps ≤ 1; this is how the
polymorphism census classifies it). The lived order adds the degeneracy condition of
`OrderDegeneracy.lived_iff`. Here it says that the writers contain no cycle, and this alone
encodes Hamiltonian paths:

* `twoPort_lived_iff_hamPath`: the public state "1 at `s` and `t`, 2 everywhere else" is
  reached by some order of the curriculum iff the graph has a Hamiltonian `s`–`t` path.

Hamiltonian path between two given vertices is NP-complete, and a lived history is checked in
polynomial time by greedy peeling (`peel_exact`). So deciding whether a public state has a lived
past is NP-complete for this rule, while its per-port constraint is in P. At `t = 1` with the
same lessons the problem is perfect matching (`lived_iff` with `degenerate_one_iff`), in P.
-/

namespace D1

open Finset

variable {α : Type*} [DecidableEq α]

/-- The public state of the reduction: one dose at `s` and `t`, two everywhere else. -/
def hamState (s t : α) : α → ℕ := fun v => if v = s ∨ v = t then 1 else 2

/-- The edges of a vertex sequence, as 2-port lessons, in order. -/
def pathEdges : List α → List (Finset α)
  | a :: b :: l => {a, b} :: pathEdges (b :: l)
  | _ => []

/-- A Hamiltonian `s`–`t` path of the graph whose edges are the lessons of `c`. -/
def HamPath [Fintype α] (c : Multiset (Finset α)) (s t : α) (P : List α) : Prop :=
  P.Nodup ∧ (∀ v, v ∈ P) ∧ P.head? = some s ∧ P.getLast? = some t ∧ ∀ T ∈ pathEdges P, T ∈ c

/-! ## Paths -/

theorem mem_of_mem_pathEdges : ∀ {P : List α} {T : Finset α}, T ∈ pathEdges P → ∀ x ∈ T, x ∈ P
  | [], _, h => by simp [pathEdges] at h
  | [_], _, h => by simp [pathEdges] at h
  | a :: b :: l, T, h => by
    intro x hx
    rcases List.mem_cons.1 h with rfl | h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp
    · exact List.mem_cons_of_mem _ (mem_of_mem_pathEdges h x hx)

theorem pathEdges_nodup : ∀ {P : List α}, P.Nodup → (pathEdges P).Nodup
  | [], _ => by simp [pathEdges]
  | [_], _ => by simp [pathEdges]
  | a :: b :: l, h => by
    rw [pathEdges, List.nodup_cons]
    refine ⟨fun hm => ?_, pathEdges_nodup (List.nodup_cons.1 h).2⟩
    have := mem_of_mem_pathEdges hm a (by simp)
    exact (List.nodup_cons.1 h).1 this

/-- Degrees along a path: inner vertices have two edges, the two ends one. -/
theorem cnt_pathEdges : ∀ {P : List α}, P.Nodup → P ≠ [] → ∀ v,
    cnt (pathEdges P : Multiset (Finset α)) v + (if P.head? = some v then 1 else 0) +
      (if P.getLast? = some v then 1 else 0) = if v ∈ P then 2 else 0
  | [], _, h, _ => absurd rfl h
  | [a], _, _, v => by
    by_cases hv : v = a
    · subst hv; simp [pathEdges, cnt_zero]
    · simp [pathEdges, cnt_zero, hv, Ne.symm hv]
  | a :: b :: l, h, _, v => by
    have ih := cnt_pathEdges (List.nodup_cons.1 h).2 (List.cons_ne_nil b l) v
    have hab : a ≠ b := fun e => (List.nodup_cons.1 h).1 (e ▸ List.mem_cons_self ..)
    have haQ : a ∉ b :: l := (List.nodup_cons.1 h).1
    rw [pathEdges, ← Multiset.cons_coe, cnt_cons, List.getLast?_cons_cons]
    simp only [List.head?_cons, Option.some.injEq] at ih ⊢
    by_cases hva : v = a
    · subst hva
      have hb : ¬ b = v := fun e => hab e.symm
      simp only [Finset.mem_insert, Finset.mem_singleton, true_or, ite_true, List.mem_cons_self,
        haQ, ite_false] at ih ⊢
      have hl : ¬ (b :: l).getLast? = some v := by
        intro e
        exact haQ (List.mem_of_getLast? e)
      simp [hb, hl] at ih
      simp [hl]
      omega
    · by_cases hvb : v = b
      · subst hvb
        simp only [Finset.mem_insert, Finset.mem_singleton, or_true, ite_true,
          List.mem_cons_self, Ne.symm hva] at ih ⊢
        simp at ih ⊢
        omega
      · have hn : v ∉ ({a, b} : Finset α) := by simp [hva, hvb]
        simp only [hn, ite_false, Ne.symm hva, List.mem_cons, hva, false_or] at ih ⊢
        simp only [Ne.symm hvb, ite_false] at ih ⊢
        omega

/-- Living the edges of a path in order is a write order at `t = 2`. -/
theorem validOrder_path {C : ℕ} (hC : 2 ≤ C) :
    ∀ (Q : List α) (a : α) (A : Multiset (Finset α)), (a :: Q).Nodup →
      (∀ v ∈ Q, cnt A v = 0) → cnt A a ≤ 1 → ValidOrder 2 C A (pathEdges (a :: Q))
  | [], _, _, _, _, _ => trivial
  | b :: R, a, A, h, h0, ha => by
    have hab : a ≠ b := fun e => (List.nodup_cons.1 h).1 (e ▸ List.mem_cons_self ..)
    have hb0 : cnt A b = 0 := h0 b (List.mem_cons_self ..)
    refine ⟨⟨?_, b, by simp, by omega⟩, ?_⟩
    · unfold load; rw [Finset.sum_pair hab]; omega
    · refine validOrder_path hC R b _ (List.nodup_cons.1 h).2 (fun v hv => ?_) ?_
      · have hva : v ≠ a := fun e => (List.nodup_cons.1 h).1 (e ▸ List.mem_cons_of_mem _ hv)
        have hvb : v ≠ b := fun e => (List.nodup_cons.1 (List.nodup_cons.1 h).2).1 (e ▸ hv)
        rw [cnt_cons, h0 v (List.mem_cons_of_mem _ hv)]
        simp [hva, hvb]
      · rw [cnt_cons, hb0]; simp

/-! ## From an acyclic degree pattern to a Hamiltonian path -/

/-- Writers of two ports with degree 1 at `s` and `t`, 2 elsewhere on `V` and 0 outside, and with
no cycle (`Degenerate 2`), are the edges of a Hamiltonian `s`–`t` path of `V`. -/
theorem path_of_degrees : ∀ (n : ℕ) (V : Finset α) (s t : α) (S : Multiset (Finset α)),
    V.card = n → s ∈ V → t ∈ V → s ≠ t → (∀ T ∈ S, T.card = 2) →
    (∀ v, cnt S v = if v ∈ V then (if v = s ∨ v = t then 1 else 2) else 0) →
    Degenerate 2 S →
    ∃ P : List α, P.Nodup ∧ (∀ v, v ∈ P ↔ v ∈ V) ∧ P.head? = some s ∧
      P.getLast? = some t ∧ ∀ T ∈ pathEdges P, T ∈ S := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V s t S hn hsV htV hst hS2 hdeg hD
  -- the edge at s
  have hs1 : cnt S s = 1 := by rw [hdeg]; simp [hsV]
  obtain ⟨e, heS, hse⟩ : ∃ e ∈ S, s ∈ e := by
    have : 0 < Multiset.card (S.filter fun T => s ∈ T) := by
      have : cnt S s = Multiset.card (S.filter fun T => s ∈ T) := rfl
      omega
    obtain ⟨e, he⟩ := Multiset.card_pos_iff_exists_mem.1 this
    exact ⟨e, (Multiset.mem_filter.1 he).1, (Multiset.mem_filter.1 he).2⟩
  obtain ⟨u, hus, rfl⟩ : ∃ u, u ≠ s ∧ e = {s, u} := by
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 (hS2 _ heS)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hse
    rcases hse with rfl | rfl
    · exact ⟨y, Ne.symm hxy, rfl⟩
    · exact ⟨x, hxy, Finset.pair_comm _ _⟩
  set S' := S.erase {s, u} with hS'
  have hcnt' : ∀ v, cnt S' v + (if v ∈ ({s, u} : Finset α) then 1 else 0) = cnt S v := by
    intro v; rw [← cnt_cons, Multiset.cons_erase heS]
  have hD' : Degenerate 2 S' := fun S'' h h0 => hD S'' (h.trans (Multiset.erase_le _ _)) h0
  have huV : u ∈ V := by
    by_contra huV
    have := hcnt' u; rw [hdeg u] at this; simp [huV] at this
  by_cases hut : u = t
  · subst hut
    -- no edge is left: every vertex of a remaining edge would have degree 2 in S'
    have hS'0 : S' = 0 := by
      by_contra h0
      obtain ⟨T, hT, hl⟩ := hD' S' le_rfl h0
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (hS2 T (Multiset.mem_of_mem_erase hT))
      have key : ∀ w ∈ ({a, b} : Finset α), cnt S' w = cnt (S'.erase {a, b}) w + 1 ∧
          cnt S' w = 2 := by
        intro w hw
        have hpos : cnt S' w = cnt (S'.erase {a, b}) w + 1 := by
          rw [← Multiset.cons_erase hT, cnt_cons, ite_eq_left hw, Multiset.erase_cons_head]
        refine ⟨hpos, ?_⟩
        have h1 := hcnt' w
        rw [hdeg w] at h1
        by_cases hwV : w ∈ V
        · by_cases hw2 : w = s ∨ w = u
          · have : w ∈ ({s, u} : Finset α) := by rcases hw2 with rfl | rfl <;> simp
            simp only [hwV, hw2, this, ite_true] at h1
            omega
          · have : w ∉ ({s, u} : Finset α) := by simpa using hw2
            simp only [hwV, hw2, this, ite_true, ite_false] at h1
            omega
        · simp only [hwV, ite_false] at h1
          omega
      have hla : load (cnt (S'.erase {a, b})) {a, b} = 2 := by
        unfold load
        rw [Finset.sum_pair hab]
        have ha := key a (by simp)
        have hb := key b (by simp)
        omega
      omega
    refine ⟨[s, u], by simp [Ne.symm hus], fun v => ?_, rfl, rfl, ?_⟩
    · constructor
      · intro hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact hsV
        · exact htV
      · intro hv
        have h1 := hcnt' v
        rw [hS'0, cnt_zero, hdeg v] at h1
        by_contra hn
        have hn' : ¬ (v = s ∨ v = u) := by simpa using hn
        have : v ∉ ({s, u} : Finset α) := by simpa using hn
        simp [hv, hn', this] at h1
    · intro T hT
      simp only [pathEdges, List.mem_cons, List.not_mem_nil, or_false] at hT
      rw [hT]; exact heS
  · -- u is an inner vertex: remove s and the edge {s, u}, and continue from u
    have hu2 : cnt S u = 2 := by rw [hdeg u]; simp [huV, hus, hut]
    have hcard : (V.erase s).card < n := by
      rw [Finset.card_erase_of_mem hsV, ← hn]
      exact Nat.sub_lt (Finset.card_pos.2 ⟨s, hsV⟩) Nat.one_pos
    have hdeg' : ∀ v, cnt S' v =
        if v ∈ V.erase s then (if v = u ∨ v = t then 1 else 2) else 0 := by
      intro v
      have h1 := hcnt' v
      rw [hdeg v] at h1
      by_cases hvs : v = s
      · subst hvs
        simp only [hsV, true_or, ite_true, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_erase, ne_eq, not_true_eq_false, false_and, ite_false] at h1 ⊢
        omega
      · by_cases hvu : v = u
        · subst hvu
          simp only [huV, hvs, hut, or_false, ite_true, ite_false, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_erase, ne_eq, not_false_eq_true, and_self,
            or_true] at h1 ⊢
          omega
        · have hn : v ∉ ({s, u} : Finset α) := by simp [hvs, hvu]
          simp only [hn, ite_false, add_zero, Finset.mem_erase, ne_eq, hvs, not_false_eq_true,
            true_and, hvu, false_or] at h1 ⊢
          exact h1
    obtain ⟨P', hnd, hmem, hhead, hlast, hedges⟩ :=
      ih _ hcard (V.erase s) u t S' rfl (Finset.mem_erase.2 ⟨hus, huV⟩)
        (Finset.mem_erase.2 ⟨Ne.symm hst, htV⟩) hut
        (fun T hT => hS2 T (Multiset.mem_of_mem_erase hT)) hdeg' hD'
    obtain ⟨R, rfl⟩ : ∃ R, P' = u :: R := by
      cases P' with
      | nil => simp at hhead
      | cons x R => simp only [List.head?_cons, Option.some.injEq] at hhead; exact ⟨R, hhead ▸ rfl⟩
    have hsP : s ∉ u :: R := fun h => by simpa using (hmem s).1 h
    refine ⟨s :: u :: R, List.nodup_cons.2 ⟨hsP, hnd⟩, fun v => ?_, rfl, ?_, ?_⟩
    · rw [List.mem_cons, hmem v, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨_, h⟩)
        · exact hsV
        · exact h
      · intro hv
        by_cases hvs : v = s
        · exact Or.inl hvs
        · exact Or.inr ⟨hvs, hv⟩
    · rw [List.getLast?_cons_cons]; exact hlast
    · intro T hT
      rw [pathEdges, List.mem_cons] at hT
      rcases hT with rfl | hT
      · exact heS
      · exact Multiset.mem_of_mem_erase (hedges T hT)

/-! ## Main theorem -/

/-- **A2.** With 2-port lessons, `t = 2` and `C ≥ 2`, the public state "1 at `s` and `t`, 2
elsewhere" has a lived past iff the curriculum graph has a Hamiltonian `s`–`t` path. -/
theorem twoPort_lived_iff_hamPath [Fintype α] {C : ℕ} (hC : 2 ≤ C) {c : Multiset (Finset α)}
    (hc2 : ∀ T ∈ c, T.card = 2) {s t : α} (hst : s ≠ t) :
    (∃ S, Lived 2 C c (hamState s t) S) ↔ ∃ P, HamPath c s t P := by
  constructor
  · rintro ⟨S, hL⟩
    obtain ⟨hSc, -, hg, -, hD⟩ := (lived_iff hC c _ S).1 hL
    obtain ⟨P, hnd, hmem, hh, hl, he⟩ :=
      path_of_degrees _ Finset.univ s t S rfl (Finset.mem_univ _) (Finset.mem_univ _) hst
        (fun T hT => hc2 T (Multiset.mem_of_le hSc hT))
        (fun v => by rw [← hg]; simp [hamState]) hD
    exact ⟨P, hnd, fun v => (hmem v).2 (Finset.mem_univ v), hh, hl,
      fun T hT => Multiset.mem_of_le hSc (he T hT)⟩
  · rintro ⟨P, hPnd, hall, hh, hl, he⟩
    obtain ⟨Q, rfl⟩ : ∃ Q, P = s :: Q := by
      cases P with
      | nil => simp at hh
      | cons x Q => simp only [List.head?_cons, Option.some.injEq] at hh; exact ⟨Q, hh ▸ rfl⟩
    refine ⟨(pathEdges (s :: Q) : Multiset (Finset α)), (lived_iff hC c _ _).2 ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [Multiset.le_iff_subset (Multiset.coe_nodup.2 (pathEdges_nodup hPnd))]
      intro T hT; exact he T (Multiset.mem_coe.1 hT)
    · intro T hT
      exact Finset.card_pos.1 (by rw [hc2 T (he T (Multiset.mem_coe.1 hT))]; omega)
    · funext v
      have h := cnt_pathEdges hPnd (List.cons_ne_nil s Q) v
      rw [hh, hl] at h
      simp only [Option.some.injEq, hall v, ite_true] at h
      unfold hamState
      by_cases hvs : v = s
      · subst hvs; simp [Ne.symm hst] at h ⊢; omega
      · by_cases hvt : v = t
        · subst hvt; simp [hvs, Ne.symm hvs] at h ⊢; omega
        · simp [hvs, hvt, Ne.symm hvs, Ne.symm hvt] at h ⊢; omega
    · intro T hT hP
      have hTc : T ∈ c := Multiset.mem_of_le (Multiset.sub_le_self _ _) hT
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (hc2 T hTc)
      have := hP.1
      unfold load at this
      rw [Finset.sum_pair hab] at this
      unfold hamState at this
      split_ifs at this <;> omega
    · intro S' hS' h0
      have hv := validOrder_path hC Q s 0 hPnd (fun v _ => by simp [cnt_zero])
        (by simp [cnt_zero])
      exact validOrder_degenerate hv S' (by simpa using hS') (fun h => h0 (Multiset.le_zero.1 h))

end D1
