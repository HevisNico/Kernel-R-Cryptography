import LawPreload

/-! # Preload gadgets for every threshold `t ≥ 3`

Gadgets are multigraphs (parallel lessons allowed) on the ports `ℕ`, with root `0`.

* `gadget3` (`t = 3`): a double edge `{0, 1}`.
* `twoHub m a` (`t = m + 3a + 2 ≥ 4`, `m ≤ 2`): two hubs `1` and `2` joined by `m` parallel
  edges, the root `0` joined once to each hub, and `a` connectors per hub (ports `3 + i` at hub
  `1`, `3 + a + i` at hub `2`), each joined to its hub by a triple edge. Every hub has degree
  `t - 1`, every connector degree 3, the root degree 2.

Main results
* `gadget3_spec`, `twoHub_spec` : the gadget conditions of `LawPreload.GadgetSpec`.
* `gadget_exists` : for every `t ≥ 3` some gadget meets `GadgetSpec t`.
* `bipartite_lived_iff_hamPath` : for `3 ≤ t ≤ C`, recovering a lived past with 2-port lessons
  encodes Hamiltonian `s`–`s'` path in bipartite multigraphs (NP-complete).
-/

namespace LawGadget

open Finset D1 LawPreload

/-- A list is a write order if each of its lessons passes at every count of writers below a
common bound. -/
theorem valid_of_bound {α : Type*} [DecidableEq α] {t C : ℕ} (B : Multiset (Finset α)) :
    ∀ (l : List (Finset α)), (∀ T ∈ l, ∀ A', T ::ₘ A' ≤ B → Passes t C (cnt A') T) →
      ∀ A, A + (l : Multiset (Finset α)) ≤ B → ValidOrder t C A l
  | [], _, _, _ => trivial
  | T :: l, hP, A, hA => by
    have hA' : (T ::ₘ A) + (l : Multiset (Finset α)) ≤ B := by
      rwa [← Multiset.cons_coe, Multiset.add_cons, ← Multiset.cons_add] at hA
    refine ⟨hP T (List.mem_cons_self ..) A (le_trans (Multiset.le_add_right _ _) hA'), ?_⟩
    exact valid_of_bound B l (fun U hU => hP U (List.mem_cons_of_mem _ hU)) _ hA'

theorem cnt_replicate (k : ℕ) (U : Finset ℕ) (p : ℕ) :
    cnt (Multiset.replicate k U) p = if p ∈ U then k else 0 := by
  induction k with
  | zero => simp [cnt_zero]
  | succ k ih => rw [Multiset.replicate_succ, cnt_cons, ih]; split_ifs <;> omega

theorem cnt_le_of_cons {α : Type*} [DecidableEq α] {T : Finset α} {A B : Multiset (Finset α)}
    (h : T ::ₘ A ≤ B) {p : α} (hp : p ∈ T) : cnt A p + 1 ≤ cnt B p := by
  have := cnt_mono h p
  rwa [cnt_cons, ite_eq_left hp] at this

/-! ## `t = 3` -/

/-- The gadget for `t = 3`: a double edge from the root. -/
def gadget3 : Multiset (Finset ℕ) := Multiset.replicate 2 {0, 1}

theorem gadget3_spec : GadgetSpec 3 gadget3 := by
  have h0 : cnt gadget3 0 = 2 := by rw [gadget3, cnt_replicate]; simp
  have h1 : cnt gadget3 1 = 2 := by rw [gadget3, cnt_replicate]; simp
  refine ⟨fun U hU => ?_, h0, fun U hU => ?_, ?_⟩
  · rw [gadget3, Multiset.mem_replicate] at hU; rw [hU.2]; rfl
  · rw [gadget3, Multiset.mem_replicate] at hU
    rw [hU.2]
    unfold load
    rw [Finset.sum_pair (by decide), h0, h1]
    decide
  · refine ⟨[{0, 1}, {0, 1}], rfl, ?_, ?_, trivial⟩
    · refine ⟨?_, 0, by simp, by simp [cnt_zero]⟩
      simp [load, cnt_zero]
    · refine ⟨?_, 0, by simp, ?_⟩
      · unfold load; rw [Finset.sum_pair (by decide), cnt_cons, cnt_cons, cnt_zero]; simp
      · rw [cnt_cons, cnt_zero]; simp

/-! ## `t ≥ 4`: two hubs -/

/-- `m` parallel edges between the hubs. -/
def bundle (m : ℕ) : Multiset (Finset ℕ) := Multiset.replicate m {1, 2}

/-- Connectors of hub `1`. -/
def conn1 (a : ℕ) : Multiset (Finset ℕ) := ∑ i ∈ range a, Multiset.replicate 3 {1, 3 + i}

/-- Connectors of hub `2`. -/
def conn2 (a : ℕ) : Multiset (Finset ℕ) := ∑ i ∈ range a, Multiset.replicate 3 {2, 3 + a + i}

/-- The root edges. -/
def roots : Multiset (Finset ℕ) := {{0, 1}, {0, 2}}

/-- The two-hub gadget. -/
def twoHub (m a : ℕ) : Multiset (Finset ℕ) := bundle m + (conn1 a + conn2 a) + roots

theorem cnt_bundle (m p : ℕ) : cnt (bundle m) p = if p = 1 ∨ p = 2 then m else 0 := by
  rw [bundle, cnt_replicate]; simp

theorem cnt_roots (p : ℕ) :
    cnt roots p = (if p = 0 then 2 else 0) + (if p = 1 ∨ p = 2 then 1 else 0) := by
  simp only [roots, Multiset.insert_eq_cons, cnt_cons, cnt_singleton, Finset.mem_insert,
    Finset.mem_singleton]
  by_cases h0 : p = 0
  · subst h0; simp
  · by_cases h1 : p = 1
    · subst h1; simp
    · by_cases h2 : p = 2
      · subst h2; simp
      · simp [h0, h1, h2]

theorem cnt_conn1 (a p : ℕ) :
    cnt (conn1 a) p = if p = 1 then 3 * a else if 3 ≤ p ∧ p < 3 + a then 3 else 0 := by
  rw [conn1, cnt_finsetSum]
  simp only [cnt_replicate, Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : p = 1
  · subst h1
    rw [ite_eq_left rfl, Finset.sum_const_nat (m := 3) (fun i _ => by simp), Finset.card_range, mul_comm]
  · rw [ite_eq_right h1]
    by_cases h : 3 ≤ p ∧ p < 3 + a
    · rw [ite_eq_left h, Finset.sum_eq_single (p - 3)]
      · rw [ite_eq_left (Or.inr (by omega))]
      · intro i _ hi; rw [ite_eq_right]; omega
      · intro hp; simp at hp; omega
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_range] at hi
      rw [ite_eq_right]; omega

theorem cnt_conn2 (a p : ℕ) :
    cnt (conn2 a) p = if p = 2 then 3 * a else if 3 + a ≤ p ∧ p < 3 + 2 * a then 3 else 0 := by
  rw [conn2, cnt_finsetSum]
  simp only [cnt_replicate, Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : p = 2
  · subst h1
    rw [ite_eq_left rfl, Finset.sum_const_nat (m := 3) (fun i _ => by simp), Finset.card_range, mul_comm]
  · rw [ite_eq_right h1]
    by_cases h : 3 + a ≤ p ∧ p < 3 + 2 * a
    · rw [ite_eq_left h, Finset.sum_eq_single (p - 3 - a)]
      · rw [ite_eq_left (Or.inr (by omega))]
      · intro i _ hi; rw [ite_eq_right]; omega
      · intro hp; simp at hp; omega
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_range] at hi
      rw [ite_eq_right]; omega

theorem cnt_twoHub (m a p : ℕ) : cnt (twoHub m a) p =
    (if p = 1 ∨ p = 2 then m else 0) +
      ((if p = 1 then 3 * a else if 3 ≤ p ∧ p < 3 + a then 3 else 0) +
        (if p = 2 then 3 * a else if 3 + a ≤ p ∧ p < 3 + 2 * a then 3 else 0)) +
      ((if p = 0 then 2 else 0) + (if p = 1 ∨ p = 2 then 1 else 0)) := by
  rw [twoHub, LawCapped.cnt_add, LawCapped.cnt_add, LawCapped.cnt_add, cnt_bundle, cnt_conn1,
    cnt_conn2, cnt_roots]

theorem mem_conn1 {a : ℕ} {T : Finset ℕ} : T ∈ conn1 a ↔ ∃ i < a, T = {1, 3 + i} := by
  rw [conn1, Multiset.mem_sum]
  simp

theorem mem_conn2 {a : ℕ} {T : Finset ℕ} : T ∈ conn2 a ↔ ∃ i < a, T = {2, 3 + a + i} := by
  rw [conn2, Multiset.mem_sum]
  simp

theorem twoHub_spec {t m a : ℕ} (hm : m ≤ 2) (ht : t = m + 3 * a + 2) (ht4 : 4 ≤ t) :
    GadgetSpec t (twoHub m a) := by
  have c0 : cnt (twoHub m a) 0 = 2 := by
    rw [cnt_twoHub]; simp
  have c1 : cnt (twoHub m a) 1 = t - 1 := by
    rw [cnt_twoHub]; simp; split_ifs <;> omega
  have c2 : cnt (twoHub m a) 2 = t - 1 := by
    rw [cnt_twoHub]; simp; omega
  have cc1 : ∀ i < a, cnt (twoHub m a) (3 + i) = 3 := by
    intro i hi; rw [cnt_twoHub]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have cc2 : ∀ i < a, cnt (twoHub m a) (3 + a + i) = 3 := by
    intro i hi; rw [cnt_twoHub]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  refine ⟨?_, c0, ?_, ?_⟩
  · -- two ports per lesson
    intro U hU
    simp only [twoHub, Multiset.mem_add] at hU
    rcases hU with (hU | hU | hU) | hU
    · rw [bundle, Multiset.mem_replicate] at hU; rw [hU.2]; rfl
    · obtain ⟨i, -, rfl⟩ := mem_conn1.1 hU; exact Finset.card_pair (by omega)
    · obtain ⟨i, -, rfl⟩ := mem_conn2.1 hU; exact Finset.card_pair (by omega)
    · simp only [roots, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hU
      rcases hU with rfl | rfl <;> rfl
  · -- stuck
    intro U hU
    simp only [twoHub, Multiset.mem_add] at hU
    rcases hU with (hU | hU | hU) | hU
    · rw [bundle, Multiset.mem_replicate] at hU
      rw [hU.2]; unfold load; rw [Finset.sum_pair (by decide), c1, c2]
      simp; omega
    · obtain ⟨i, hi, rfl⟩ := mem_conn1.1 hU
      unfold load; rw [Finset.sum_pair (by omega), c1, cc1 i hi, Finset.card_pair (by omega)]
      rw [ite_eq_right (by simp; omega)]; omega
    · obtain ⟨i, hi, rfl⟩ := mem_conn2.1 hU
      unfold load; rw [Finset.sum_pair (by omega), c2, cc2 i hi, Finset.card_pair (by omega)]
      rw [ite_eq_right (by simp; omega)]; omega
    · simp only [roots, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hU
      rcases hU with rfl | rfl
      · unfold load; rw [Finset.sum_pair (by decide), c0, c1]; simp; omega
      · unfold load; rw [Finset.sum_pair (by decide), c0, c2]; simp; omega
  · -- release: bundle, then connectors, then the two root edges
    refine ⟨(bundle m).toList ++ (conn1 a + conn2 a).toList ++ [{0, 1}, {0, 2}], ?_, ?_⟩
    · rw [← Multiset.coe_add, ← Multiset.coe_add, Multiset.coe_toList, Multiset.coe_toList]
      rfl
    · have hB : ∀ p, cnt (bundle m + (conn1 a + conn2 a)) p =
          cnt (twoHub m a) p - cnt roots p := by
        intro p
        rw [twoHub, LawCapped.cnt_add (bundle m + _), Nat.add_sub_cancel]
      rw [validOrder_append_list, validOrder_append_list]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · refine valid_of_bound (bundle m) _ (fun T hT A' hA' => ?_) 0 (by simp)
        have hT' := (Multiset.mem_toList.1 hT)
        rw [bundle, Multiset.mem_replicate] at hT'
        obtain ⟨-, rfl⟩ := hT'
        have h1 := cnt_le_of_cons hA' (p := 1) (by simp)
        have h2 := cnt_le_of_cons hA' (p := 2) (by simp)
        rw [cnt_bundle] at h1 h2
        simp at h1 h2
        refine ⟨?_, 1, by simp, by omega⟩
        unfold load; rw [Finset.sum_pair (by decide)]; omega
      · refine valid_of_bound (bundle m + (conn1 a + conn2 a)) _ (fun T hT A' hA' => ?_) _
          (by rw [Multiset.zero_add, Multiset.coe_toList, Multiset.coe_toList])
        have hT' := (Multiset.mem_toList.1 hT)
        rcases Multiset.mem_add.1 hT' with hT' | hT'
        · obtain ⟨i, hi, rfl⟩ := mem_conn1.1 hT'
          have h1 := cnt_le_of_cons hA' (p := 1) (by simp)
          have h2 := cnt_le_of_cons hA' (p := 3 + i) (by simp)
          rw [hB, c1, cnt_roots] at h1
          rw [hB, cc1 i hi, cnt_roots] at h2
          simp at h1
          rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h2
          refine ⟨?_, 3 + i, by simp, by omega⟩
          unfold load; rw [Finset.sum_pair (by omega)]; omega
        · obtain ⟨i, hi, rfl⟩ := mem_conn2.1 hT'
          have h1 := cnt_le_of_cons hA' (p := 2) (by simp)
          have h2 := cnt_le_of_cons hA' (p := 3 + a + i) (by simp)
          rw [hB, c2, cnt_roots] at h1
          rw [hB, cc2 i hi, cnt_roots] at h2
          simp at h1
          rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h2
          refine ⟨?_, 3 + a + i, by simp, by omega⟩
          unfold load; rw [Finset.sum_pair (by omega)]; omega
      · have e : (0 : Multiset (Finset ℕ)) + ↑((bundle m).toList ++ (conn1 a + conn2 a).toList) =
            bundle m + (conn1 a + conn2 a) := by
          rw [Multiset.zero_add, ← Multiset.coe_add, Multiset.coe_toList, Multiset.coe_toList]
        rw [e]
        have b0 : cnt (bundle m + (conn1 a + conn2 a)) 0 = 0 := by
          rw [hB, c0, cnt_roots]; simp
        have b1 : cnt (bundle m + (conn1 a + conn2 a)) 1 = t - 2 := by
          rw [hB, c1, cnt_roots]; simp; omega
        have b2 : cnt (bundle m + (conn1 a + conn2 a)) 2 = t - 2 := by
          rw [hB, c2, cnt_roots]; simp; omega
        refine ⟨⟨?_, 0, by simp, by omega⟩, ⟨?_, 0, by simp, ?_⟩, trivial⟩
        · unfold load; rw [Finset.sum_pair (by decide), b0, b1]; omega
        · unfold load; rw [Finset.sum_pair (by decide), cnt_cons, cnt_cons, b0, b2]; simp; omega
        · rw [cnt_cons, b0]; simp; omega

/-- **Gadgets exist for every `t ≥ 3`.** -/
theorem gadget_exists {t : ℕ} (ht : 3 ≤ t) : ∃ K, GadgetSpec t K := by
  rcases Nat.lt_or_ge t 4 with h | h
  · obtain rfl : t = 3 := by omega
    exact ⟨_, gadget3_spec⟩
  · exact ⟨_, twoHub_spec (t := t) (m := (t - 2) % 3) (a := (t - 2) / 3) (by omega) (by omega) h⟩

/-- **2-port lessons, `3 ≤ t ≤ C`: the past encodes Hamiltonian path.** For every such `t` there
is a gadget `K` such that, for every bipartite multigraph `E` on `V` (sides `A` and its
complement) and `s ≠ s'`, the target `preTarget K A (t - 2) s s'` of the curriculum
`preCurr E K A (t - 2)` (all lessons of two ports) is lived iff `E` has a Hamiltonian `s`–`s'`
path. -/
theorem bipartite_lived_iff_hamPath {t C : ℕ} (ht : 3 ≤ t) (htC : t ≤ C) :
    ∃ K : Multiset (Finset ℕ), (∀ U ∈ K, U.card = 2) ∧
      ∀ {V : Type} [DecidableEq V] [Fintype V] (E : Multiset (Finset V)) (A : Finset V),
        (∀ T ∈ E, T.card = 2 ∧ (T ∩ A).card = 1) → ∀ {s s' : V}, s ≠ s' →
          ((∃ S, Lived t C (preCurr E K A (t - 2)) (preTarget K A (t - 2) s s') S) ↔
            ∃ P, HamPath E s s' P) := by
  obtain ⟨K, hK⟩ := gadget_exists ht
  exact ⟨K, hK.1, fun E A hE _ _ hss => preload_lived_iff ht htC hK hE hss⟩

end LawGadget
