import LawCapped
import LawReduce
import Mathlib.Data.Finset.Preimage

/-! # Band reductions: NP-hardness for every `t ≤ kC - 1` when `k ≥ 3` and `C ≥ 2`

A *core instance* on ports `β` has three disjoint kinds of ports: *exact* ports `E` (target
`τ x < C`, "exactly one option through `x`"), *colours* `Col` (target `C`, "at least one option"),
and *free* ports `Free` (target `C`, no constraint); and a family `O` of option lessons.
The *padded* curriculum adds, at each port `y`, `δ y` dummy lessons `{y} ∪ {m private ports}`;
private ports have target `1`. Ports of the padded instance are `β ⊕ (β × ℕ × Fin m)`.

Main results
1. `padded_lived_iff` : under the numeric conditions of `LawCapped.count_collapse`, the padded
   target is lived iff some sub-family `O' ≤ O` puts exactly one option through every exact port
   and at least one through every colour. The order never matters.
2. `band_lived_iff` : band `j` (`1 ≤ j ≤ k`): options with `j` exact ports and `k - j` colour or
   free ports, uniform exact target `v = max 1 ⌈(t - (k-j)C)/j⌉`, padding with `m = k - 1`
   private ports (every lesson then has exactly `k` ports). It applies whenever
   `(k - j) C < t ≤ kC - j`.
3. `band_cover` : for `C ≥ 2`, every `1 ≤ t ≤ kC - 1` lies in some band `j ∈ [1, k]`.

Reading of band `j` (combinatorial problem whose instances are exactly the lived targets):
* `j ≥ 3`, no colours: exact cover by `j`-sets (NP-complete for every `j ≥ 3`);
* `j = 2`: a perfect matching of the graph on `E` (edges `T ∩ E`) whose edges meet every colour;
* `j = 1`: one option per exact port (a group) such that the chosen options meet every colour.
NP-hardness of the `j = 2` and `j = 1` problems from SAT (an even cycle per variable, resp. a
cyclic implication chain per variable) is argued on paper and checked by brute force
(`dichotomy/learning-laws/check_bands.py`); it is not formalised.
-/

namespace LawBands

open Finset D1 LawCapped

variable {β : Type*} [DecidableEq β] {m : ℕ}

/-- Ports of the padded instance: core ports and private ports `(anchor, dummy index, slot)`. -/
abbrev Port (β : Type*) (m : ℕ) := β ⊕ (β × ℕ × Fin m)

/-- A core lesson, on the core ports of the padded instance. -/
def lift (T : Finset β) : Finset (Port β m) := T.map Function.Embedding.inl

/-- The `i`-th dummy lesson at port `x`: `x` and `m` private ports. -/
def dummy (m : ℕ) (x : β) (i : ℕ) : Finset (Port β m) :=
  insert (Sum.inl x) ((Finset.univ : Finset (Fin m)).image fun s => Sum.inr (x, i, s))

/-- All dummies: `δ x` of them at every port `x ∈ P`. -/
def dummies (m : ℕ) (P : Finset β) (δ : β → ℕ) : Multiset (Finset (Port β m)) :=
  ∑ x ∈ P, (Multiset.range (δ x)).map (dummy m x)

/-- The padded curriculum. -/
def padded (m : ℕ) (O : Multiset (Finset β)) (P : Finset β) (δ : β → ℕ) :
    Multiset (Finset (Port β m)) :=
  O.map lift + dummies m P δ

/-- The padded target: `τ` on core ports, `1` on the private ports in use. -/
def padTarget (P : Finset β) (τ δ : β → ℕ) : Port β m → ℕ
  | .inl y => τ y
  | .inr (x, i, _) => if x ∈ P ∧ i < δ x then 1 else 0

/-! ## Counting in the padded instance -/

theorem cnt_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (M : ι → Multiset (Finset (Port β m)))
    (p : Port β m) : cnt (∑ i ∈ s, M i) p = ∑ i ∈ s, cnt (M i) p := by
  induction s using Finset.induction_on with
  | empty => simp [cnt_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cnt_add, ih]

omit [DecidableEq β] in
theorem mem_lift_inl {T : Finset β} {y : β} : (Sum.inl y : Port β m) ∈ lift T ↔ y ∈ T := by
  simp [lift]

omit [DecidableEq β] in
theorem not_mem_lift_inr {T : Finset β} {z : β × ℕ × Fin m} : (Sum.inr z : Port β m) ∉ lift T := by
  simp [lift]

theorem cnt_lift_inl (O : Multiset (Finset β)) (y : β) :
    cnt (O.map (lift (m := m))) (Sum.inl y) = cnt O y := by
  unfold cnt
  rw [Multiset.filter_map, Multiset.card_map]
  congr 2
  funext T
  simp [Function.comp, mem_lift_inl]

theorem cnt_lift_inr (O : Multiset (Finset β)) (z : β × ℕ × Fin m) :
    cnt (O.map (lift (m := m))) (Sum.inr z) = 0 := by
  unfold cnt
  rw [Multiset.filter_map, Multiset.card_map, Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro T _
  simp [Function.comp, not_mem_lift_inr]

theorem mem_dummy_inl {x y : β} {i : ℕ} : (Sum.inl y : Port β m) ∈ dummy m x i ↔ y = x := by
  simp [dummy]

theorem mem_dummy_inr {x : β} {i : ℕ} {z : β × ℕ × Fin m} :
    (Sum.inr z : Port β m) ∈ dummy m x i ↔ z.1 = x ∧ z.2.1 = i := by
  obtain ⟨a, b, s⟩ := z
  simp [dummy, eq_comm]

theorem cnt_block_inl (x y : β) (n : ℕ) :
    cnt ((Multiset.range n).map (dummy m x)) (Sum.inl y) = if y = x then n else 0 := by
  unfold cnt
  rw [Multiset.filter_map, Multiset.card_map]
  by_cases h : y = x
  · subst h; simp [Function.comp, mem_dummy_inl]
  · simp [Function.comp, mem_dummy_inl, h]

theorem cnt_block_inr (x : β) (n : ℕ) (z : β × ℕ × Fin m) :
    cnt ((Multiset.range n).map (dummy m x)) (Sum.inr z) = if z.1 = x ∧ z.2.1 < n then 1 else 0 := by
  unfold cnt
  rw [Multiset.filter_map, Multiset.card_map]
  have hf : (Multiset.range n).filter ((fun T => (Sum.inr z : Port β m) ∈ T) ∘ dummy m x) =
      (Multiset.range n).filter (fun i => z.1 = x ∧ z.2.1 = i) := by
    congr 1; funext i; simp [Function.comp, mem_dummy_inr]
  rw [hf]
  by_cases h1 : z.1 = x
  · simp only [h1, true_and]
    rw [← Multiset.count_eq_card_filter_eq]
    by_cases h2 : z.2.1 < n
    · rw [ite_eq_left h2]
      exact Multiset.count_eq_one_of_mem (Multiset.nodup_range n) (Multiset.mem_range.2 h2)
    · rw [ite_eq_right h2]
      exact Multiset.count_eq_zero.2 (by simpa using h2)
  · simp [h1]

theorem cnt_dummies_inl (P : Finset β) (δ : β → ℕ) (y : β) :
    cnt (dummies m P δ) (Sum.inl y) = if y ∈ P then δ y else 0 := by
  unfold dummies
  rw [cnt_sum]
  simp only [cnt_block_inl]
  rw [Finset.sum_ite_eq]

theorem cnt_dummies_inr (P : Finset β) (δ : β → ℕ) (z : β × ℕ × Fin m) :
    cnt (dummies m P δ) (Sum.inr z) = if z.1 ∈ P ∧ z.2.1 < δ z.1 then 1 else 0 := by
  unfold dummies
  rw [cnt_sum]
  simp only [cnt_block_inr]
  have : ∀ x ∈ P, (if z.1 = x ∧ z.2.1 < δ x then 1 else 0) =
      if z.1 = x then (if z.2.1 < δ z.1 then 1 else 0) else 0 := by
    intro x _
    by_cases h : z.1 = x
    · subst h; simp
    · simp [h]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
  by_cases h1 : z.1 ∈ P <;> by_cases h2 : z.2.1 < δ z.1 <;> simp [h1, h2]

theorem mem_dummies {P : Finset β} {δ : β → ℕ} {T : Finset (Port β m)} :
    T ∈ dummies m P δ ↔ ∃ x ∈ P, ∃ i < δ x, dummy m x i = T := by
  unfold dummies
  rw [Multiset.mem_sum]
  simp

omit [DecidableEq β] in
/-- Sub-families of the lifted options are lifts of sub-families. -/
theorem le_map_lift {O : Multiset (Finset β)} {O'' : Multiset (Finset (Port β m))}
    (h : O'' ≤ O.map lift) : ∃ O' ≤ O, O'' = O'.map lift := by
  let un : Finset (Port β m) → Finset β := fun U => U.preimage Sum.inl Sum.inl_injective.injOn
  have hun : ∀ T : Finset β, un (lift T) = T := by
    intro T; ext y; simp [un, lift]
  refine ⟨O''.map un, ?_, ?_⟩
  · have := Multiset.map_le_map (f := un) h
    rwa [Multiset.map_map, show un ∘ lift = id from funext hun, Multiset.map_id] at this
  · rw [Multiset.map_map]
    conv_lhs => rw [← Multiset.map_id O'']
    refine Multiset.map_congr rfl fun U hU => ?_
    obtain ⟨T, -, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_le h hU)
    simp [Function.comp, hun]

/-! ## The padded instance -/

/-- **Padded instances collapse to counting.** -/
theorem padded_lived_iff {t C : ℕ} (hC : 1 ≤ C) (hm : 1 ≤ m) (E Col Free : Finset β)
    (τ δ : β → ℕ) (O : Multiset (Finset β))
    (hτ0 : ∀ y, y ∉ E ∪ Col ∪ Free → τ y = 0)
    (hEx : ∀ x ∈ E, τ x < C ∧ τ x = δ x + 1)
    (hCol : ∀ y ∈ Col, τ y = C ∧ δ y + 1 = C)
    (hFree : ∀ y ∈ Free, τ y = C ∧ C ≤ δ y)
    (hanchor : ∀ y ∈ E ∪ Col ∪ Free, 0 < δ y → τ y < t ∨ (τ y < C ∧ τ y ≤ t))
    (hO : ∀ T ∈ O, T ⊆ E ∪ Col ∪ Free ∧ (T ∩ E).Nonempty ∧
      (T.filter (· ∉ E)).card * C < t ∧ t ≤ ∑ p ∈ T, τ p) :
    (∃ S, Lived t C (padded m O (E ∪ Col ∪ Free) δ) (padTarget (E ∪ Col ∪ Free) τ δ) S) ↔
      ∃ O' ≤ O, (∀ x ∈ E, cnt O' x = 1) ∧ ∀ y ∈ Col, 1 ≤ cnt O' y := by
  set P := E ∪ Col ∪ Free with hP
  set g : Port β m → ℕ := padTarget P τ δ with hg
  have hcntO : ∀ (O' : Multiset (Finset β)), O' ≤ O → ∀ y, y ∉ P → cnt O' y = 0 := by
    intro O' hO' y hy
    unfold cnt
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro T hT hyT
    exact hy ((hO T (Multiset.mem_of_le hO' hT)).1 hyT)
  rw [padded, count_collapse hC (O.map lift) (dummies m P δ) (E.map Function.Embedding.inl) g]
  · constructor
    · rintro ⟨O'', hO'', hcap⟩
      obtain ⟨O', hO', rfl⟩ := le_map_lift hO''
      refine ⟨O', hO', fun x hx => ?_, fun y hy => ?_⟩
      · have := congrFun hcap (Sum.inl x)
        simp only [capCnt, cnt_add, cnt_dummies_inl, cnt_lift_inl, hg, padTarget] at this
        have hxP : x ∈ P := by rw [hP]; simp [hx]
        rw [ite_eq_left hxP] at this
        obtain ⟨h1, h2⟩ := hEx x hx
        omega
      · have := congrFun hcap (Sum.inl y)
        simp only [capCnt, cnt_add, cnt_dummies_inl, cnt_lift_inl, hg, padTarget] at this
        have hyP : y ∈ P := by rw [hP]; simp [hy]
        rw [ite_eq_left hyP] at this
        obtain ⟨h1, h2⟩ := hCol y hy
        omega
    · rintro ⟨O', hO', hex, hcol⟩
      refine ⟨O'.map lift, Multiset.map_le_map hO', ?_⟩
      funext p
      rcases p with y | z
      · simp only [capCnt, cnt_add, cnt_dummies_inl, cnt_lift_inl, hg, padTarget]
        by_cases hyP : y ∈ P
        · rw [ite_eq_left hyP]
          rw [hP] at hyP
          simp only [Finset.mem_union] at hyP
          rcases hyP with (hyE | hyC) | hyF
          · have := hex y hyE; have := hEx y hyE; omega
          · have := hcol y hyC; have := hCol y hyC; omega
          · have := hFree y hyF; omega
        · rw [ite_eq_right hyP, hcntO O' hO' y hyP, hτ0 y hyP]; simp
      · simp only [capCnt, cnt_add, cnt_dummies_inr, cnt_lift_inr, hg, padTarget]
        split_ifs <;> omega
  · -- dummies
    intro T hT
    obtain ⟨x, hxP, i, hi, rfl⟩ := mem_dummies.1 hT
    have hpriv : ∀ q ∈ (dummy m x i).erase (Sum.inl x),
        cnt (O.map lift + dummies m P δ) q = 1 ∧ g q = 1 := by
      intro q hq
      rcases q with y | z
      · simp [dummy] at hq
      · have hz := (mem_dummy_inr.1 (Finset.mem_of_mem_erase hq))
        obtain ⟨a, b, s⟩ := z
        simp only at hz
        obtain ⟨rfl, rfl⟩ := hz
        refine ⟨?_, ?_⟩
        · rw [cnt_add, cnt_lift_inr, cnt_dummies_inr]; simp [hxP, hi]
        · simp [hg, padTarget, hxP, hi]
    refine ⟨Sum.inl x, Finset.mem_insert_self _ _, ?_, ⟨Sum.inr (x, i, ⟨0, hm⟩), ?_⟩, hpriv⟩
    · simpa [hg, padTarget] using hanchor x hxP (by omega)
    · simp [dummy]
  · -- exact ports
    intro x' hx'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hx'
    have hxP : x ∈ P := by rw [hP]; simp [hx]
    obtain ⟨h1, h2⟩ := hEx x hx
    simp only [hg, padTarget, Function.Embedding.inl_apply, cnt_dummies_inl, ite_eq_left hxP]
    exact ⟨h1, h2⟩
  · -- options
    intro T' hT'
    obtain ⟨T, hT, rfl⟩ := Multiset.mem_map.1 hT'
    obtain ⟨-, ⟨x, hx⟩, hcard, hload⟩ := hO T hT
    refine ⟨⟨Sum.inl x, ?_⟩, ?_, ?_⟩
    · simp only [Finset.mem_inter] at hx ⊢
      exact ⟨mem_lift_inl.2 hx.1, Finset.mem_map.2 ⟨x, hx.2, rfl⟩⟩
    · have : (lift T).filter (· ∉ E.map Function.Embedding.inl) =
          (T.filter (· ∉ E)).map (Function.Embedding.inl (β := β × ℕ × Fin m)) := by
        ext p
        rcases p with y | z
        · simp [lift]
        · simp [lift]
      rw [this, Finset.card_map]
      exact hcard
    · unfold load lift
      rw [Finset.sum_map]
      simpa [hg, padTarget] using hload

/-! ## Bands -/

/-- The uniform exact target of band `j`. -/
def bandTarget (k j t C : ℕ) : ℕ := max 1 (LawDichotomy.ceilDiv (t - (k - j) * C) j)

/-- The dummy numbers of a band instance. -/
def bandDummies (E Col : Finset β) (k j t C : ℕ) : β → ℕ :=
  fun y => if y ∈ E then bandTarget k j t C - 1 else if y ∈ Col then C - 1 else C

/-- The core targets of a band instance. -/
def bandTau (E Col Free : Finset β) (k j t C : ℕ) : β → ℕ :=
  fun y => if y ∈ E then bandTarget k j t C else if y ∈ Col ∪ Free then C else 0

theorem bandTarget_spec {k j t C : ℕ} (hC : 2 ≤ C) (hj : 1 ≤ j) (hjk : j ≤ k) (hlo : (k - j) * C < t)
    (hhi : t + j ≤ k * C) :
    1 ≤ bandTarget k j t C ∧ bandTarget k j t C < C ∧ bandTarget k j t C ≤ t ∧
      t ≤ j * bandTarget k j t C + (k - j) * C := by
  unfold bandTarget
  set s := t - (k - j) * C with hs
  have hsj : s ≤ j * (C - 1) := by
    have : k * C = (k - j) * C + j * C := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hjk]
    rw [Nat.mul_sub, mul_one]
    have : j ≤ j * C := Nat.le_mul_of_pos_right j (by omega)
    omega
  have hc1 : LawDichotomy.ceilDiv s j ≤ C - 1 := by
    by_contra h
    rw [not_le, Nat.lt_iff_add_one_le, ← Nat.lt_iff_add_one_le, LawDichotomy.lt_ceilDiv hj] at h
    have : C - 1 + 1 ≤ LawDichotomy.ceilDiv s j := by omega
    have h2 := (LawDichotomy.lt_ceilDiv (s := C - 1) (t := s) hj).1 (by omega)
    omega
  have hc2 : LawDichotomy.ceilDiv s j ≤ s := by
    by_contra h
    rw [not_le, LawDichotomy.lt_ceilDiv hj] at h
    have : s ≤ j * s := Nat.le_mul_of_pos_left s hj
    omega
  have hc3 : s ≤ j * LawDichotomy.ceilDiv s j := by
    by_contra h
    rw [not_le] at h
    have h2 := (LawDichotomy.lt_ceilDiv (s := LawDichotomy.ceilDiv s j) (t := s) hj).2 h
    omega
  refine ⟨le_max_left _ _, ?_, ?_, ?_⟩
  · rcases le_total 1 (LawDichotomy.ceilDiv s j) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  · rcases le_total 1 (LawDichotomy.ceilDiv s j) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  · have : j * LawDichotomy.ceilDiv s j ≤ j * max 1 (LawDichotomy.ceilDiv s j) :=
      Nat.mul_le_mul_left j (le_max_right _ _)
    omega

/-- **Band `j`.** Options with `j` exact ports and `k - j` colour or free ports, uniform exact
target `bandTarget`, padded with `k - 1` private ports per dummy (every lesson has exactly `k`
ports). For `(k - j) C < t ≤ kC - j`, the target is lived iff some sub-family of options puts
exactly one option through every exact port and at least one through every colour. -/
theorem band_lived_iff {k j t C : ℕ} (hk : 2 ≤ k) (hC : 2 ≤ C) (hj : 1 ≤ j) (hjk : j ≤ k)
    (hlo : (k - j) * C < t) (hhi : t + j ≤ k * C) (E Col Free : Finset β)
    (hEC : Disjoint E Col) (hEF : Disjoint E Free) (hCF : Disjoint Col Free)
    (hsat : j < k ∨ (Col = ∅ ∧ Free = ∅)) (O : Multiset (Finset β))
    (hO : ∀ T ∈ O, T ⊆ E ∪ Col ∪ Free ∧ (T ∩ E).card = j ∧ T.card = k) :
    (∃ S, Lived t C (padded (k - 1) O (E ∪ Col ∪ Free) (bandDummies E Col k j t C))
        (padTarget (E ∪ Col ∪ Free) (bandTau E Col Free k j t C) (bandDummies E Col k j t C)) S) ↔
      ∃ O' ≤ O, (∀ x ∈ E, cnt O' x = 1) ∧ ∀ y ∈ Col, 1 ≤ cnt O' y := by
  obtain ⟨hv1, hvC, hvt, hvsum⟩ := bandTarget_spec hC hj hjk hlo hhi
  have hCt : j < k → C < t := by
    intro h
    have : 1 * C ≤ (k - j) * C := Nat.mul_le_mul_right C (by omega)
    omega
  have hnE : ∀ y, y ∉ E → y ∈ Col ∪ Free → (C < t) := by
    intro y hyE hy
    rcases hsat with h | ⟨h1, h2⟩
    · exact hCt h
    · simp [h1, h2] at hy
  apply padded_lived_iff (by omega) (by omega) E Col Free
  · intro y hy
    simp only [Finset.mem_union, not_or] at hy
    simp [bandTau, hy.1.1, hy.1.2, hy.2]
  · intro x hx
    simp only [bandTau, bandDummies, hx, ite_true]
    omega
  · intro y hy
    have hyE : y ∉ E := Finset.disjoint_right.1 hEC hy
    simp [bandTau, bandDummies, hyE, hy]
    omega
  · intro y hy
    have hyE : y ∉ E := Finset.disjoint_right.1 hEF hy
    have hyC : y ∉ Col := Finset.disjoint_right.1 hCF hy
    exact ⟨by simp [bandTau, hyE, hy], by simp [bandDummies, hyE, hyC]⟩
  · intro y hy _
    by_cases hyE : y ∈ E
    · simp only [bandTau, ite_eq_left hyE]; right; exact ⟨hvC, hvt⟩
    · have hy' : y ∈ Col ∪ Free := by
        simp only [Finset.mem_union] at hy ⊢
        rcases hy with (h | h) | h
        · exact absurd h hyE
        · exact Or.inl h
        · exact Or.inr h
      simp only [bandTau, ite_eq_right hyE, ite_eq_left hy']
      left; exact hnE y hyE hy'
  · intro T hT
    obtain ⟨hsub, hcE, hcard⟩ := hO T hT
    have hfilter : (T.filter (· ∉ E)).card = k - j := by
      have h1 := Finset.card_filter_add_card_filter_not (s := T) (fun p => p ∈ E)
      rw [Finset.filter_mem_eq_inter, hcE, hcard] at h1
      omega
    refine ⟨hsub, ?_, ?_, ?_⟩
    · rw [← Finset.card_pos, hcE]; omega
    · rw [hfilter]; exact hlo
    · have hsplit := Finset.sum_filter_add_sum_filter_not T (fun p => p ∈ E)
        (bandTau E Col Free k j t C)
      have h1 : ∑ p ∈ T.filter (fun p => p ∈ E), bandTau E Col Free k j t C p = j * bandTarget k j t C := by
        rw [Finset.sum_congr rfl (fun p hp =>
          (show bandTau E Col Free k j t C p = bandTarget k j t C by
            simp [bandTau, (Finset.mem_filter.1 hp).2])),
          Finset.sum_const_nat (fun _ _ => rfl), Finset.filter_mem_eq_inter, hcE]
      have h2 : ∑ p ∈ T.filter (fun p => p ∉ E), bandTau E Col Free k j t C p = (k - j) * C := by
        rw [Finset.sum_congr rfl (fun p hp => by
          have hpE := (Finset.mem_filter.1 hp).2
          have hpCF : p ∈ Col ∪ Free := by
            have := hsub (Finset.mem_filter.1 hp).1
            simp only [Finset.mem_union] at this ⊢
            rcases this with (h | h) | h
            · exact absurd h hpE
            · exact Or.inl h
            · exact Or.inr h
          show bandTau E Col Free k j t C p = C
          simp only [bandTau, ite_eq_right hpE, ite_eq_left hpCF]),
          Finset.sum_const_nat (fun _ _ => rfl), hfilter]
      omega

/-- **The bands cover every threshold.** For `C ≥ 2` and `1 ≤ t ≤ kC - 1`, some band
`j ∈ [1, k]` contains `t`. -/
theorem band_cover {k t C : ℕ} (hC : 2 ≤ C) (ht : 1 ≤ t) (htk : t + 1 ≤ k * C) :
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ (k - j) * C < t ∧ t + j ≤ k * C := by
  obtain ⟨q, hq⟩ : ∃ q, q = (t - 1) / C := ⟨_, rfl⟩
  have h1 : q * C ≤ t - 1 := by rw [hq]; exact Nat.div_mul_le_self _ _
  have h2 : t - 1 < (q + 1) * C := by
    rw [hq, add_mul, one_mul]
    have := Nat.lt_div_mul_add (a := t - 1) (b := C) (by omega)
    omega
  have hqk : q < k := by
    by_contra h
    have : k * C ≤ q * C := Nat.mul_le_mul_right C (by omega)
    omega
  refine ⟨k - q, by omega, by omega, ?_, ?_⟩
  · rw [Nat.sub_sub_self hqk.le]; omega
  · rcases Nat.lt_or_ge (q + 1) k with h | h
    · obtain ⟨r, hr⟩ : ∃ r, k = q + 1 + r := ⟨k - (q + 1), by omega⟩
      have hr1 : 1 ≤ r := by omega
      have hkC : k * C = (q + 1) * C + r * C := by rw [hr, Nat.add_mul]
      have : r + 1 ≤ r * C := by nlinarith
      have hkq : k - q = r + 1 := by omega
      rw [hkq]; omega
    · have : k - q = 1 := by omega
      rw [this]; omega

end LawBands
