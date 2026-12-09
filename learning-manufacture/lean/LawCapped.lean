import OrderDegeneracy

/-! # The capped regime: lived states for every threshold, and count collapse

`OrderDegeneracy.lived_iff` describes lived histories for `t ≤ C`, where no write is ever
clipped. For `t > C` a port can be pushed past the cap, and its state is `min C (#writers)`.
This file extends the description to every `t` and `C`, then isolates a class of curricula in
which the order never matters: deciding whether a state is lived is a pure counting problem.

Main results
1. `lived_iff_cap` : for every `t` and `C`, `(c, g, S)` is lived iff `S ≤ c`, `g` is the capped
   count of the writers, every non-writer is blocked at `g`, and the writers have a write order
   at capped states (`CValidOrder`).
2. `count_collapse` : let the curriculum be options `O` plus dummies `D`, where every dummy has an
   *anchor* port (below `t`, or below `C` and at most `t`) and at least one *private* port (in no other lesson, target 1), every
   *exact* port `x ∈ E` has `g x < C` and exactly one more unit of target than its dummies, and
   every option meets `E`, has fewer than `t / C` ports outside `E`, and is blocked at `g`. Then
   `g` is lived iff some sub-family `O' ≤ O` gives the right capped counts. The witness order is
   explicit: options first, dummies after.
-/

namespace LawCapped

open Finset D1

variable {α : Type*} [DecidableEq α]

/-- The capped count of the writers `A` at port `p`. -/
def capCnt (C : ℕ) (A : Multiset (Finset α)) (p : α) : ℕ := min C (cnt A p)

/-- A write order at capped states. -/
def CValidOrder (t C : ℕ) : Multiset (Finset α) → List (Finset α) → Prop
  | _, [] => True
  | A, T :: l => Passes t C (capCnt C A) T ∧ CValidOrder t C (T ::ₘ A) l

theorem cnt_add (A B : Multiset (Finset α)) (p : α) : cnt (A + B) p = cnt A p + cnt B p := by
  simp [cnt, Multiset.filter_add]

theorem capCnt_zero (C : ℕ) : capCnt C (0 : Multiset (Finset α)) = 0 := by
  funext p; simp [capCnt, cnt_zero]

theorem capCnt_mono (C : ℕ) {S S' : Multiset (Finset α)} (h : S ≤ S') (p : α) :
    capCnt C S p ≤ capCnt C S' p :=
  min_le_min le_rfl (cnt_mono h p)

/-- A capped write is one more writer, capped. -/
theorem write_capCnt (C : ℕ) (A : Multiset (Finset α)) (T : Finset α) :
    write C (capCnt C A) T = capCnt C (T ::ₘ A) := by
  funext p
  unfold write capCnt
  rw [cnt_cons]
  split_ifs <;> omega

theorem cvalid_append (t C : ℕ) :
    ∀ (A : Multiset (Finset α)) (l₁ l₂ : List (Finset α)),
      CValidOrder t C A (l₁ ++ l₂) ↔
        CValidOrder t C A l₁ ∧ CValidOrder t C (A + (l₁ : Multiset (Finset α))) l₂
  | A, [], l₂ => by simp [CValidOrder]
  | A, U :: l, l₂ => by
    have hA : A + ((U :: l : List (Finset α)) : Multiset (Finset α)) = (U ::ₘ A) + l := by
      rw [← Multiset.cons_coe, Multiset.add_cons, Multiset.cons_add]
    simp only [List.cons_append, CValidOrder, cvalid_append t C (U ::ₘ A) l l₂, hA, and_assoc]

/-- A list is a write order if each of its lessons passes at every capped state of writers
below a common bound. -/
theorem cvalid_of_bound {t C : ℕ} (B : Multiset (Finset α)) :
    ∀ (l : List (Finset α)), (∀ T ∈ l, ∀ A', T ::ₘ A' ≤ B → Passes t C (capCnt C A') T) →
      ∀ A, A + (l : Multiset (Finset α)) ≤ B → CValidOrder t C A l
  | [], _, _, _ => trivial
  | T :: l, hP, A, hA => by
    have hA' : (T ::ₘ A) + (l : Multiset (Finset α)) ≤ B := by
      rwa [← Multiset.cons_coe, Multiset.add_cons, ← Multiset.cons_add] at hA
    refine ⟨hP T (List.mem_cons_self ..) A (le_trans (Multiset.le_add_right _ _) hA'), ?_⟩
    exact cvalid_of_bound B l (fun U hU => hP U (List.mem_cons_of_mem _ hU)) _ hA'

theorem run_blocked_cap (t C : ℕ) (g : α → ℕ) :
    ∀ m : List (Finset α), (∀ T ∈ m, ¬ Passes t C g T) → run t C g m = (g, 0)
  | [], _ => rfl
  | T :: m, h => by
    rw [run, ite_eq_right (h T (List.mem_cons_self ..))]
    exact run_blocked_cap t C g m fun U hU => h U (List.mem_cons_of_mem _ hU)

theorem run_valid_cap {t C : ℕ} (m : List (Finset α)) :
    ∀ (A : Multiset (Finset α)) (l : List (Finset α)), CValidOrder t C A l →
      run t C (capCnt C A) (l ++ m) =
        ((run t C (capCnt C (A + (l : Multiset (Finset α)))) m).1,
          (l : Multiset (Finset α)) + (run t C (capCnt C (A + (l : Multiset (Finset α)))) m).2)
  | A, [], _ => by simp
  | A, U :: l, ⟨hU, hl⟩ => by
    have hA : A + ((U :: l : List (Finset α)) : Multiset (Finset α)) = (U ::ₘ A) + l := by
      rw [← Multiset.cons_coe, Multiset.add_cons, Multiset.cons_add]
    rw [List.cons_append, run, ite_eq_left hU, write_capCnt, run_valid_cap m (U ::ₘ A) l hl, hA]
    simp [Multiset.cons_add, ← Multiset.cons_coe]

/-- Everything a run produces from a capped state, for every `t` and `C`. -/
theorem run_spec_cap {t C : ℕ} :
    ∀ (A : Multiset (Finset α)) (h : List (Finset α)),
      (run t C (capCnt C A) h).1 = capCnt C (A + (run t C (capCnt C A) h).2) ∧
      (run t C (capCnt C A) h).2 ≤ h ∧
      (∀ T ∈ (h : Multiset (Finset α)) - (run t C (capCnt C A) h).2,
        ¬ Passes t C (run t C (capCnt C A) h).1 T) ∧
      ∃ l : List (Finset α), (l : Multiset (Finset α)) = (run t C (capCnt C A) h).2 ∧
        CValidOrder t C A l
  | A, [] => by
    refine ⟨by simp [run], by simp [run], by simp [run], [], by simp [run], trivial⟩
  | A, T :: h => by
    by_cases hP : Passes t C (capCnt C A) T
    · have hr : run t C (capCnt C A) (T :: h) =
          ((run t C (capCnt C (T ::ₘ A)) h).1, T ::ₘ (run t C (capCnt C (T ::ₘ A)) h).2) := by
        rw [run, ite_eq_left hP, write_capCnt]
      obtain ⟨e1, e2, e3, l, el, vl⟩ := run_spec_cap (T ::ₘ A) h
      rw [hr]
      refine ⟨?_, ?_, ?_, T :: l, ?_, hP, vl⟩
      · simp only [e1, Multiset.cons_add, Multiset.add_cons]
      · rw [← Multiset.cons_coe]; exact Multiset.cons_le_cons T e2
      · rw [← Multiset.cons_coe, Multiset.sub_cons, Multiset.erase_cons_head]; exact e3
      · rw [← Multiset.cons_coe, el]
    · have hr : run t C (capCnt C A) (T :: h) = run t C (capCnt C A) h := by
        rw [run, ite_eq_right hP]
      obtain ⟨e1, e2, e3, l, el, vl⟩ := run_spec_cap A h
      rw [hr]
      refine ⟨e1, ?_, ?_, l, el, vl⟩
      · rw [← Multiset.cons_coe]; exact e2.trans (Multiset.le_cons_self _ T)
      · rw [← Multiset.cons_coe, Multiset.cons_sub_of_le _ e2]
        intro U hU
        rcases Multiset.mem_cons.1 hU with rfl | hU
        · refine not_passes_mono (fun p => ?_) hP
          rw [e1]; exact capCnt_mono C (Multiset.le_add_right _ _) p
        · exact e3 U hU

/-- **Lived histories in the capped regime.** For every threshold `t` and cap `C`, a writer set
`S` and a state `g` come from some order of the curriculum `c` iff `S ≤ c`, `g` is the capped
count of `S`, every non-writer is blocked at `g`, and `S` has a write order at capped states. -/
theorem lived_iff_cap {t C : ℕ} (c : Multiset (Finset α)) (g : α → ℕ) (S : Multiset (Finset α)) :
    Lived t C c g S ↔
      S ≤ c ∧ g = capCnt C S ∧ (∀ T ∈ c - S, ¬ Passes t C g T) ∧
        ∃ l : List (Finset α), (l : Multiset (Finset α)) = S ∧ CValidOrder t C 0 l := by
  constructor
  · rintro ⟨h, rfl, hr⟩
    obtain ⟨e1, e2, e3, l, el, vl⟩ := run_spec_cap (t := t) (C := C) 0 h
    rw [capCnt_zero, hr] at e1 e2 e3 el
    dsimp only at e1 e2 e3 el
    simp only [Multiset.zero_add] at e1
    exact ⟨e2, e1, e3, l, el, vl⟩
  · rintro ⟨hSc, rfl, hb, l, hl, vl⟩
    refine ⟨l ++ (c - S).toList, ?_, ?_⟩
    · rw [← Multiset.coe_add, Multiset.coe_toList, hl, add_tsub_cancel_of_le hSc]
    · have := run_valid_cap (c - S).toList 0 l vl
      rw [capCnt_zero] at this
      rw [this, Multiset.zero_add, hl,
        run_blocked_cap t C (capCnt C S) _ (fun T hT => hb T (Multiset.mem_toList.1 hT))]
      simp

/-! ## Count collapse -/

/-- A lesson through a port whose every lesson is a writer is a writer. -/
theorem mem_of_cnt_le {S c : Multiset (Finset α)} (hSc : S ≤ c) {w : α} (hw : cnt c w ≤ cnt S w)
    {T : Finset α} (hT : T ∈ c) (hwT : w ∈ T) : T ∈ S := by
  have hle : S.filter (fun U => w ∈ U) ≤ c.filter (fun U => w ∈ U) :=
    Multiset.filter_le_filter _ hSc
  have heq := Multiset.eq_of_le_of_card_le hle hw
  have : T ∈ S.filter (fun U => w ∈ U) := by rw [heq]; exact Multiset.mem_filter.2 ⟨hT, hwT⟩
  exact (Multiset.mem_filter.1 this).1

/-- Copies of a lesson through `w` are counted by `w`. -/
theorem count_le_cnt (M : Multiset (Finset α)) {T : Finset α} {w : α} (hw : w ∈ T) :
    Multiset.count T M ≤ cnt M w := by
  unfold cnt
  rw [← Multiset.count_filter_of_pos (p := fun U => w ∈ U) hw]
  exact Multiset.count_le_card _ _

/-- **Count collapse.** See the module docstring for the hypotheses. Under them, the state `g`
is lived iff some sub-family of options, together with all dummies, has capped counts `g`. -/
theorem count_collapse {t C : ℕ} (hC : 1 ≤ C) (O D : Multiset (Finset α)) (E : Finset α)
    (g : α → ℕ)
    (hD : ∀ T ∈ D, ∃ x ∈ T, (g x < t ∨ (g x < C ∧ g x ≤ t)) ∧ (T.erase x).Nonempty ∧
      ∀ q ∈ T.erase x, cnt (O + D) q = 1 ∧ g q = 1)
    (hE : ∀ x ∈ E, g x < C ∧ g x = cnt D x + 1)
    (hO : ∀ T ∈ O, (T ∩ E).Nonempty ∧ (T.filter (· ∉ E)).card * C < t ∧ t ≤ load g T) :
    (∃ S, Lived t C (O + D) g S) ↔ ∃ O' ≤ O, capCnt C (D + O') = g := by
  constructor
  · rintro ⟨S, hL⟩
    obtain ⟨hSc, hg, -, -⟩ := (lived_iff_cap _ g S).1 hL
    -- every dummy is a writer, through one of its private ports
    have hDS : D ≤ S := by
      rw [Multiset.le_iff_count]
      intro T
      by_cases hT : T ∈ D
      · obtain ⟨x, -, -, ⟨q, hq⟩, hpriv⟩ := hD T hT
        obtain ⟨hcq, hgq⟩ := hpriv q hq
        have hqT : q ∈ T := Finset.mem_of_mem_erase hq
        have h1 : Multiset.count T D ≤ 1 := by
          have := count_le_cnt (O + D) hqT
          rw [hcq] at this
          exact le_trans (Multiset.count_le_of_le T (Multiset.le_add_left _ _)) this
        have hS : cnt (O + D) q ≤ cnt S q := by
          rw [hcq]
          have : min C (cnt S q) = 1 := by rw [← hgq, hg]; rfl
          omega
        have hTS : T ∈ S := mem_of_cnt_le hSc hS (Multiset.mem_add.2 (Or.inr hT)) hqT
        exact h1.trans (Multiset.one_le_count_iff_mem.2 hTS)
      · rw [Multiset.count_eq_zero.2 hT]; exact Nat.zero_le _
    refine ⟨S - D, ?_, ?_⟩
    · rw [tsub_le_iff_left, add_comm]; exact hSc
    · rw [add_tsub_cancel_of_le hDS, hg]
  · rintro ⟨O', hO', hg⟩
    have hexact : ∀ x ∈ E, cnt O' x = 1 := by
      intro x hx
      obtain ⟨h1, h2⟩ := hE x hx
      have : min C (cnt (D + O') x) = g x := by rw [← hg]; rfl
      rw [cnt_add] at this
      omega
    refine ⟨D + O', (lived_iff_cap _ g _).2 ⟨?_, hg.symm, ?_, ?_⟩⟩
    · rw [add_comm D O']; exact add_le_add hO' le_rfl
    · intro T hT hP
      rw [add_comm D O', add_tsub_add_eq_tsub_right] at hT
      have hTO : T ∈ O := Multiset.mem_of_le (Multiset.sub_le_self _ _) hT
      exact absurd hP.1 (not_lt.2 (hO T hTO).2.2)
    · refine ⟨O'.toList ++ D.toList, ?_, ?_⟩
      · rw [← Multiset.coe_add, Multiset.coe_toList, Multiset.coe_toList, add_comm]
      · rw [cvalid_append]
        refine ⟨?_, ?_⟩
        · -- options first
          refine cvalid_of_bound O' _ (fun T hT A' hA' => ?_) 0 (by simp)
          have hTO : T ∈ O := Multiset.mem_of_le hO' (Multiset.mem_toList.1 hT)
          obtain ⟨⟨x, hx⟩, hcard, -⟩ := hO T hTO
          have hz : ∀ y ∈ T, y ∈ E → cnt A' y = 0 := by
            intro y hyT hyE
            have h1 := cnt_mono hA' y
            rw [cnt_cons, ite_eq_left hyT, hexact y hyE] at h1
            omega
          refine ⟨?_, x, (Finset.mem_inter.1 hx).1, ?_⟩
          · have hle : load (capCnt C A') T ≤ ∑ p ∈ T, if p ∉ E then C else 0 := by
              unfold load
              refine Finset.sum_le_sum fun p hp => ?_
              by_cases hpE : p ∈ E
              · rw [ite_eq_right (not_not.2 hpE)]
                simp [capCnt, hz p hp hpE]
              · rw [ite_eq_left hpE]; exact min_le_left _ _
            rw [← Finset.sum_filter, Finset.sum_const_nat (fun _ _ => rfl)] at hle
            omega
          · simp only [capCnt, hz x (Finset.mem_inter.1 hx).1 (Finset.mem_inter.1 hx).2]
            omega
        · -- dummies after
          refine cvalid_of_bound (D + O') _ (fun T hT A' hA' => ?_) _
            (by rw [Multiset.zero_add, Multiset.coe_toList, Multiset.coe_toList, add_comm])
          obtain ⟨x, hxT, hxt, ⟨q, hq⟩, hpriv⟩ := hD T (Multiset.mem_toList.1 hT)
          have hz : ∀ q ∈ T.erase x, cnt A' q = 0 := by
            intro q hq
            have h1 := cnt_mono hA' q
            have h2 := cnt_mono (show D + O' ≤ O + D by
              rw [add_comm D O']; exact add_le_add hO' le_rfl) q
            rw [cnt_cons, ite_eq_left (Finset.mem_of_mem_erase hq), (hpriv q hq).1] at *
            omega
          refine ⟨?_, q, Finset.mem_of_mem_erase hq, by simp [capCnt, hz q hq]; omega⟩
          unfold load
          rw [← Finset.add_sum_erase _ _ hxT,
            Finset.sum_eq_zero (fun p hp => by simp [capCnt, hz p hp]), add_zero]
          rcases hxt with hxt | ⟨hxC, hxt⟩
          · have h1 : capCnt C A' x ≤ capCnt C (D + O') x :=
              capCnt_mono C ((Multiset.le_cons_self _ T).trans hA') x
            rw [hg] at h1
            omega
          · have h1 := cnt_mono hA' x
            rw [cnt_cons, ite_eq_left hxT] at h1
            have h2 : min C (cnt (D + O') x) = g x := by rw [← hg]; rfl
            have h3 : capCnt C A' x ≤ cnt A' x := min_le_right _ _
            omega

end LawCapped
