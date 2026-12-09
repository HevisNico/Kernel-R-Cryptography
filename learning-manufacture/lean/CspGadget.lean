import ArrowPair
import HardHalfExpansion

/-! # The CSP-to-curriculum gadget (README §8ter)

A CSP `K : HardHalf.CSP V ι` (the structure of `HardHalf.lean`: constraints `K.con j`, each
depending only on `K.vars j`) is turned into a curriculum `gadgetCurr K` in the model of
`ArrowPair.lean` (namespace `M2`).

* **Ports** (`Port K`, exactly the used ones): `X v` for every variable, `C j` for every
  constraint, and `q j v b` for every `v ∈ K.vars j` and bit `b`. As a type,
  `V ⊕ ι ⊕ (Σ j, K.vars j × Bool)`.
* **Lessons.** `Var v b = {X v} ∪ {q j v b : v ∈ K.vars j}` (`varL`), and
  `Con j a = {C j} ∪ {q j v (!a v) : v ∈ K.vars j}` (`conL`) for every assignment `a : V → Bool`
  satisfying constraint `j`. `Con j a` depends only on `a` restricted to `K.vars j`, and so does
  `K.con j a` (`K.local_`). The curriculum lists every lesson once (`gadgetCurr_nodup`).

Main results
1. `exactCover_iff_sat` : the curriculum has an exact cover of all ports iff the CSP is
   satisfiable.
2. `arrow_disjoint_iff_unsat` : the arrow-of-time pair of the curriculum is disjoint iff the CSP
   is unsatisfiable.
3. `covered_of_locallySat` : if every `≤ s` constraints are satisfiable (`K.LocallySat s`), every
   set of at most `s` ports lies inside a packing union.
4. `depth_gt_of_locallySat`, `kappaOne_gt_of_locallySat` : then every decision tree separating
   the arrow-of-time pair has depth `> s`, and (for an unsatisfiable CSP) `κ₁ > s`.
5. Goldreich's `xorAnd` learner (`HardHalfExpansion`): `goldK_locallySat` (an expanding wiring is
   `s`-locally satisfiable for every target, by `locallySat_of_peel`), `gadget_depth_of_expands`,
   `gadget_kappaOne_of_expands`, `gadget_depth_random` (all but a `128K⁴/n` fraction of the
   wirings: depth `> s` for every `y`) and `gadget_depth_linear` (depth `> ⌊n/M⌋`,
   `M = ⌈64K⁴⌉`).

The curriculum is a `Finset.toList`, hence noncomputable; the two small examples at the end go
through the theorems, not `decide`.
-/

set_option linter.unusedSectionVars false

namespace CspGadget

open scoped List
open Finset M2 HardHalf

section Gadget

variable {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V] [DecidableEq ι]

/-- The ports of the gadget: `inl v` is `X v`, `inr (inl j)` is `C j`, and
`inr (inr ⟨j, v, b⟩)` (with `v ∈ K.vars j`) is `q j v b`. -/
def Port (K : CSP V ι) : Type _ := V ⊕ ι ⊕ (Σ j : ι, K.vars j × Bool)

variable (K : CSP V ι)

instance : DecidableEq (Port K) :=
  inferInstanceAs (DecidableEq (V ⊕ ι ⊕ (Σ j : ι, K.vars j × Bool)))

instance : Fintype (Port K) := inferInstanceAs (Fintype (V ⊕ ι ⊕ (Σ j : ι, K.vars j × Bool)))

/-- The port `X v`. -/
abbrev X (v : V) : Port K := Sum.inl v

/-- The port `C j`. -/
abbrev Cp (j : ι) : Port K := Sum.inr (Sum.inl j)

/-- The port `q j v b`, for `v ∈ K.vars j`. -/
abbrev Q (j : ι) (v : K.vars j) (b : Bool) : Port K := Sum.inr (Sum.inr ⟨j, v, b⟩)

/-- Membership in `Var v b`. -/
def inVar (v : V) (b : Bool) : Port K → Bool
  | .inl u => decide (u = v)
  | .inr (.inl _) => false
  | .inr (.inr ⟨_, x, c⟩) => decide (x.1 = v ∧ c = b)

/-- Membership in `Con j a`. -/
def inCon (j : ι) (a : V → Bool) : Port K → Bool
  | .inl _ => false
  | .inr (.inl i) => decide (i = j)
  | .inr (.inr ⟨i, x, c⟩) => decide (i = j ∧ c = !a x.1)

/-- The lesson `Var v b = {X v} ∪ {q j v b : v ∈ K.vars j}`. -/
def varL (v : V) (b : Bool) : Finset (Port K) := univ.filter fun p => inVar K v b p = true

/-- The lesson `Con j a = {C j} ∪ {q j v (!a v) : v ∈ K.vars j}`. -/
def conL (j : ι) (a : V → Bool) : Finset (Port K) := univ.filter fun p => inCon K j a p = true

variable {K}

@[simp] theorem inl_mem_varL {u v : V} {b : Bool} :
    X K u ∈ varL K v b ↔ u = v := by simp [varL, inVar]

@[simp] theorem inC_not_mem_varL {i : ι} {v : V} {b : Bool} :
    Cp K i ∉ varL K v b := by simp [varL, inVar]

@[simp] theorem inq_mem_varL {i : ι} {x : K.vars i} {c : Bool} {v : V} {b : Bool} :
    Q K i x c ∈ varL K v b ↔ x.1 = v ∧ c = b := by
  simp [varL, inVar]

@[simp] theorem inl_not_mem_conL {u : V} {j : ι} {a : V → Bool} :
    X K u ∉ conL K j a := by simp [conL, inCon]

@[simp] theorem inC_mem_conL {i j : ι} {a : V → Bool} :
    Cp K i ∈ conL K j a ↔ i = j := by simp [conL, inCon]

@[simp] theorem inq_mem_conL {i : ι} {x : K.vars i} {c : Bool} {j : ι} {a : V → Bool} :
    Q K i x c ∈ conL K j a ↔ i = j ∧ c = !a x.1 := by
  simp [conL, inCon]

variable (K)

/-- All lessons: `Var v b` for every `v, b`; `Con j a` for every `j` and every `a` satisfying
constraint `j`. As a `Finset`, each lesson occurs once. -/
def lessons : Finset (Finset (Port K)) :=
  (univ : Finset (V × Bool)).image (fun p => varL K p.1 p.2) ∪
    (univ.filter fun ja : ι × (V → Bool) => K.con ja.1 ja.2 = true).image
      (fun ja => conL K ja.1 ja.2)

/-- **The gadget curriculum** of the CSP `K`: its lessons, listed once each. -/
noncomputable def gadgetCurr : List (Finset (Port K)) := (lessons K).toList

theorem gadgetCurr_nodup : (gadgetCurr K).Nodup := nodup_toList _

variable {K}

theorem mem_lessons {L : Finset (Port K)} :
    L ∈ lessons K ↔ (∃ v b, L = varL K v b) ∨ ∃ j a, K.con j a = true ∧ L = conL K j a := by
  simp only [lessons, mem_union, mem_image, mem_univ, true_and, mem_filter, Prod.exists]
  constructor
  · rintro (⟨v, b, rfl⟩ | ⟨j, a, ha, rfl⟩)
    · exact Or.inl ⟨v, b, rfl⟩
    · exact Or.inr ⟨j, a, ha, rfl⟩
  · rintro (⟨v, b, rfl⟩ | ⟨j, a, ha, rfl⟩)
    · exact Or.inl ⟨v, b, rfl⟩
    · exact Or.inr ⟨j, a, ha, rfl⟩

theorem mem_gadgetCurr {L : Finset (Port K)} :
    L ∈ gadgetCurr K ↔ (∃ v b, L = varL K v b) ∨ ∃ j a, K.con j a = true ∧ L = conL K j a := by
  rw [gadgetCurr, mem_toList, mem_lessons]

/-! ## Disjointness -/

theorem varL_ne_conL (v : V) (b : Bool) (j : ι) (a : V → Bool) : varL K v b ≠ conL K j a := by
  intro h
  have : X K v ∈ varL K v b := by simp
  rw [h] at this
  simp at this

theorem disjoint_varL_varL {v u : V} (h : v ≠ u) (b b' : Bool) :
    Disjoint (varL K v b) (varL K u b') := by
  rw [Finset.disjoint_left]
  rintro (w | i | ⟨i, x, c⟩) h1 h2
  · simp only [inl_mem_varL] at h1 h2; exact h (h1 ▸ h2)
  · simp at h1
  · simp only [inq_mem_varL] at h1 h2; exact h (h1.1 ▸ h2.1)

/-- `Var v (a v)` and `Con j a` are disjoint: one carries `q j v (a v)`, the other
`q j v (!a v)`. -/
theorem disjoint_varL_conL (v : V) (j : ι) (a : V → Bool) :
    Disjoint (varL K v (a v)) (conL K j a) := by
  rw [Finset.disjoint_left]
  rintro (w | i | ⟨i, x, c⟩) h1 h2
  · simp at h2
  · simp at h1
  · simp only [inq_mem_varL] at h1
    simp only [inq_mem_conL] at h2
    obtain ⟨hx, rfl⟩ := h1
    rw [hx] at h2
    cases h : a v <;> simp [h] at h2

theorem disjoint_conL_conL {j i : ι} (h : j ≠ i) (a a' : V → Bool) :
    Disjoint (conL K j a) (conL K i a') := by
  rw [Finset.disjoint_left]
  rintro (w | k | ⟨k, x, c⟩) h1 h2
  · simp at h1
  · simp only [inC_mem_conL] at h1 h2; exact h (h1 ▸ h2)
  · simp only [inq_mem_conL] at h1 h2; exact h (h1.1 ▸ h2.1)

/-! ## The packing of an assignment -/

variable (K)

/-- The packing read off an assignment `z` and a set `T` of constraints: `Var v (z v)` for every
variable and `Con j z` for every `j ∈ T`. -/
def pack (z : V → Bool) (T : Finset ι) : Finset (Finset (Port K)) :=
  univ.image (fun v => varL K v (z v)) ∪ T.image (fun j => conL K j z)

/-- The constraint indices a port mentions: none for `X v`, `{j}` for `C j` and `q j v b`. -/
def cIdx : Port K → Finset ι
  | .inl _ => ∅
  | .inr (.inl i) => {i}
  | .inr (.inr ⟨i, _, _⟩) => {i}

variable {K}

theorem card_cIdx_le (p : Port K) : (cIdx K p).card ≤ 1 := by
  rcases p with v | i | ⟨i, x, c⟩ <;> simp [cIdx]

theorem pack_subset {z : V → Bool} {T : Finset ι} (hz : ∀ j ∈ T, K.con j z = true) :
    pack K z T ⊆ lessons K := by
  intro L hL
  rw [mem_lessons]
  rcases mem_union.1 hL with hL | hL
  · obtain ⟨v, -, rfl⟩ := mem_image.1 hL
    exact Or.inl ⟨v, z v, rfl⟩
  · obtain ⟨j, hj, rfl⟩ := mem_image.1 hL
    exact Or.inr ⟨j, z, hz j hj, rfl⟩

theorem pack_pairwise (z : V → Bool) (T : Finset ι) :
    ∀ L₁ ∈ pack K z T, ∀ L₂ ∈ pack K z T, L₁ ≠ L₂ → Disjoint L₁ L₂ := by
  intro L₁ h₁ L₂ h₂ hne
  rcases mem_union.1 h₁ with h₁ | h₁ <;> rcases mem_union.1 h₂ with h₂ | h₂
  · obtain ⟨v, -, rfl⟩ := mem_image.1 h₁
    obtain ⟨u, -, rfl⟩ := mem_image.1 h₂
    exact disjoint_varL_varL (fun e => hne (by rw [e])) _ _
  · obtain ⟨v, -, rfl⟩ := mem_image.1 h₁
    obtain ⟨j, -, rfl⟩ := mem_image.1 h₂
    exact disjoint_varL_conL v j z
  · obtain ⟨j, -, rfl⟩ := mem_image.1 h₁
    obtain ⟨v, -, rfl⟩ := mem_image.1 h₂
    exact (disjoint_varL_conL v j z).symm
  · obtain ⟨j, -, rfl⟩ := mem_image.1 h₁
    obtain ⟨i, -, rfl⟩ := mem_image.1 h₂
    exact disjoint_conL_conL (fun e => hne (by rw [e])) _ _

/-- The packing of `(z, T)` covers every port whose constraint indices lie in `T`: `X v` by
`Var v (z v)`, `C j` by `Con j z`, and `q j v b` by `Var v b` if `b = z v`, by `Con j z`
otherwise. -/
theorem mem_bigU_pack {z : V → Bool} {T : Finset ι} {p : Port K} (hp : cIdx K p ⊆ T) :
    p ∈ bigU (pack K z T).toList := by
  have hV : ∀ v, varL K v (z v) ∈ (pack K z T).toList := fun v =>
    mem_toList.2 (mem_union_left _ (mem_image_of_mem _ (mem_univ v)))
  have hC : ∀ j ∈ T, conL K j z ∈ (pack K z T).toList := fun j hj =>
    mem_toList.2 (mem_union_right _ (mem_image_of_mem _ hj))
  rw [mem_bigU]
  rcases p with v | i | ⟨i, x, c⟩
  · exact ⟨_, hV v, by simp⟩
  · exact ⟨_, hC i (hp (by simp [cIdx])), by simp⟩
  · by_cases hc : c = z x.1
    · exact ⟨_, hV x.1, by simp [hc]⟩
    · refine ⟨_, hC i (hp (by simp [cIdx])), ?_⟩
      simp only [inq_mem_conL, true_and]
      cases c <;> cases h : z x.1 <;> simp_all

/-- A set of pairwise disjoint lessons of the gadget, listed, is a packing of the curriculum. -/
theorem packing_of_finset {F : Finset (Finset (Port K))} (hF : F ⊆ lessons K)
    (hd : ∀ L₁ ∈ F, ∀ L₂ ∈ F, L₁ ≠ L₂ → Disjoint L₁ L₂) :
    F.toList <+~ gadgetCurr K ∧ F.toList.Pairwise Disjoint :=
  ⟨(nodup_toList F).subperm fun _ hL => mem_toList.2 (hF (mem_toList.1 hL)),
    (nodup_toList F).pairwise_of_forall_ne fun L₁ h₁ L₂ h₂ hne =>
      hd L₁ (mem_toList.1 h₁) L₂ (mem_toList.1 h₂) hne⟩

/-! ## 1. Exact covers are solutions -/

variable (K)

/-- **Cover ⇔ satisfiable.** The gadget curriculum has an exact cover of all ports iff the CSP
has a satisfying assignment.
(⇐) `Var v (z v)` for every `v` and `Con j z` for every `j`.
(⇒) The lesson through `X v` is some `Var v b`: put `z v := b`. The lesson through `C j` is some
`Con j a`; it must avoid `q j v (z v) ∈ Var v (z v)`, so `a` agrees with `z` on `K.vars j`, and
`z` satisfies constraint `j`. -/
theorem exactCover_iff_sat :
    (∃ P, ExactCover (gadgetCurr K) univ P) ↔ ∃ z : V → Bool, ∀ j, K.con j z = true := by
  constructor
  · rintro ⟨P, hP, hd, hU⟩
    have hmem : ∀ L ∈ P, L ∈ lessons K := fun L hL => mem_toList.1 (hP.subset hL)
    have hX : ∀ v, ∃ b, varL K v b ∈ P := by
      intro v
      have : X K v ∈ bigU P := hU ▸ mem_univ _
      obtain ⟨L, hL, hvL⟩ := mem_bigU.1 this
      rcases mem_lessons.1 (hmem L hL) with ⟨u, b, rfl⟩ | ⟨j, a, -, rfl⟩
      · rw [inl_mem_varL] at hvL
        subst hvL
        exact ⟨b, hL⟩
      · simp at hvL
    choose z hz using hX
    refine ⟨z, fun j => ?_⟩
    have : Cp K j ∈ bigU P := hU ▸ mem_univ _
    obtain ⟨L, hL, hjL⟩ := mem_bigU.1 this
    rcases mem_lessons.1 (hmem L hL) with ⟨u, b, rfl⟩ | ⟨i, a, ha, rfl⟩
    · simp at hjL
    · rw [inC_mem_conL] at hjL
      subst hjL
      rw [K.local_ j z a fun v hv => ?_]
      · exact ha
      by_contra hne
      have hdis : Disjoint (varL K v (z v)) (conL K j a) :=
        hd.forall (hz v) hL (varL_ne_conL _ _ _ _)
      refine Finset.disjoint_left.1 hdis (show Q K j ⟨v, hv⟩ (z v) ∈ varL K v (z v) by simp) ?_
      simp only [inq_mem_conL, true_and]
      cases h : z v <;> cases h' : a v <;> simp_all
  · rintro ⟨z, hz⟩
    obtain ⟨h1, h2⟩ := packing_of_finset (pack_subset (T := univ) fun j _ => hz j)
      (pack_pairwise z univ)
    exact ⟨_, h1, h2, eq_univ_of_forall fun p => mem_bigU_pack (subset_univ _)⟩

/-! ## 2. The arrow-of-time pair -/

/-- **Corollary.** The arrow-of-time pair of the gadget curriculum is disjoint iff the CSP is
unsatisfiable. -/
theorem arrow_disjoint_iff_unsat :
    Disjoint (arrowA (gadgetCurr K)) (arrowB (gadgetCurr K)) ↔
      ¬ ∃ z : V → Bool, ∀ j, K.con j z = true := by
  rw [arrow_disjoint_iff, exactCover_iff_sat]

/-! ## 3. Local satisfiability covers small port sets -/

variable {K}

/-- **Local satisfiability ⇒ small port sets are covered.** If every `≤ s` constraints are
satisfiable, every set `S'` of at most `s` ports lies inside a packing union: with `T` the
constraints that `S'` mentions (`|T| ≤ |S'|`) and `z` satisfying `T`, take `Var v (z v)` for every
`v` and `Con j z` for `j ∈ T`. -/
theorem covered_of_locallySat {s : ℕ} (hloc : K.LocallySat s) (S' : Finset (Port K))
    (hS : S'.card ≤ s) : Covered (gadgetCurr K) S' := by
  have hT : (S'.biUnion (cIdx K)).card ≤ s :=
    (card_biUnion_le_card_mul _ _ 1 fun p _ => card_cIdx_le p).trans (by simpa using hS)
  obtain ⟨z, hz⟩ := hloc _ hT
  obtain ⟨h1, h2⟩ := packing_of_finset (pack_subset hz) (pack_pairwise z _)
  exact ⟨_, h1, h2, fun p hp => mem_bigU_pack (subset_biUnion_of_mem _ hp)⟩

/-! ## 4. Decision trees -/

/-- **Depth > s.** If every `≤ s` constraints are satisfiable, every decision tree separating the
arrow-of-time pair of the gadget curriculum has depth greater than `s`. -/
theorem depth_gt_of_locallySat {s : ℕ} (hloc : K.LocallySat s) {T : DTree (Port K)}
    (hT : Separates T (gadgetCurr K)) : s < T.depth :=
  depth_gt_of_covered (covered_of_locallySat hloc) hT

/-- **κ₁ > s.** If the CSP is unsatisfiable but every `≤ s` constraints are satisfiable, the
least size of a set of ports lying in no packing union exceeds `s`. (For a satisfiable CSP every
set of ports is covered and `κ₁ = 0` by convention.) -/
theorem kappaOne_gt_of_locallySat {s : ℕ} (hloc : K.LocallySat s)
    (hns : ¬ ∃ z : V → Bool, ∀ j, K.con j z = true) : s < kappaOne (gadgetCurr K) := by
  have hne : {k | ∃ S : Finset (Port K), S.card = k ∧ ¬ Covered (gadgetCurr K) S}.Nonempty := by
    refine ⟨_, univ, rfl, fun ⟨P, hP, hd, hsub⟩ => hns ((exactCover_iff_sat K).1 ?_)⟩
    exact ⟨P, hP, hd, univ_subset_iff.1 hsub⟩
  obtain ⟨S, hS, hunc⟩ := Nat.sInf_mem hne
  by_contra h
  exact hunc (covered_of_locallySat hloc S (hS ▸ Nat.le_of_not_lt h))

end Gadget

/-! ## 5. Goldreich's learner on random wirings -/

section Goldreich

open OrderNecessity.GoldLocal

variable {n m : ℕ}

/-- The CSP "Goldreich's function with predicate `xorAnd` on wiring `S` outputs `y`", as in
`HardHalfExpansion` (`HardCert`). -/
abbrev goldK (S : Wiring n m) (y : Fin m → Bool) : CSP (Fin n) (Fin m) :=
  goldCSP (fun _ => xorAnd) (fun j k => S j k) y

/-- An expanding wiring makes the `xorAnd` CSP `s`-locally satisfiable, for every target `y`
(peeling, `locallySat_of_peel`, with the linear-position private bits of `expands_peel`). -/
theorem goldK_locallySat {S : Wiring n m} {s : ℕ} (h : Expands S s) (y : Fin m → Bool) :
    (goldK S y).LocallySat s := by
  refine locallySat_of_peel fun T hT hne => ?_
  obtain ⟨j, hj, k, hk, hout⟩ := expands_peel h T hT hne
  exact ⟨S j k, j, hj, sens_of_xorAt (xorAnd_xorAt k hk) fun k' hk' e => hk' ((S j).injective e),
    hout⟩

/-- **Expanding wiring.** For an expanding wiring and every target `y`, every decision tree
separating the arrow-of-time pair of the gadget curriculum of the `xorAnd` CSP has depth `> s`;
if `y` has no preimage, also `κ₁ > s`. -/
theorem gadget_depth_of_expands {S : Wiring n m} {s : ℕ} (h : Expands S s) (y : Fin m → Bool)
    {T : DTree (Port (goldK S y))} (hT : Separates T (gadgetCurr (goldK S y))) : s < T.depth :=
  depth_gt_of_locallySat (goldK_locallySat h y) hT

theorem gadget_kappaOne_of_expands {S : Wiring n m} {s : ℕ} (h : Expands S s) (y : Fin m → Bool)
    (hy : ¬ ∃ x : Fin n → Bool, ∀ j, (goldK S y).con j x = true) :
    s < kappaOne (gadgetCurr (goldK S y)) :=
  kappaOne_gt_of_locallySat (goldK_locallySat h y) hy

open Classical in
/-- **Random wirings (counting form).** With `m ≤ Δn`, `Δ ≥ 1`, `K = 4e⁵Δ`, `n ≥ 5` and
`64K⁴s ≤ n`: all but a `128K⁴/n` fraction of the `(n)₅^m` wirings have, for every target `y`,
every decision tree separating the arrow-of-time pair of the gadget curriculum of depth `> s`. -/
theorem gadget_depth_random {Δ : ℝ} (hΔ : 1 ≤ Δ) {s : ℕ} (hm : (m : ℝ) ≤ Δ * n) (hn : 5 ≤ n)
    (hs : 64 * Kc Δ ^ 4 * s ≤ n) :
    ((univ.filter fun S : Wiring n m => ¬ ∀ (y : Fin m → Bool) (T : DTree (Port (goldK S y))),
        Separates T (gadgetCurr (goldK S y)) → s < T.depth).card : ℝ) ≤
      128 * Kc Δ ^ 4 / n * Fintype.card (Wiring n m) := by
  refine le_trans (Nat.cast_le.2 (card_le_card ?_)) (card_not_expands_le hΔ hm hn hs)
  intro S hS
  simp only [mem_filter, mem_univ, true_and] at hS ⊢
  exact fun h => hS fun y T hT => gadget_depth_of_expands h y hT

open Classical in
/-- **Random wirings, linear depth.** With `m ≤ Δn`, `Δ ≥ 1`, `M = ⌈64K⁴⌉` and `n ≥ 720M`: all
but a `128K⁴/n` fraction of the wirings (`→ 0`, `exceptional_fraction_tendsto`) have, for every
target `y`, every decision tree separating the arrow-of-time pair of the gadget curriculum of
depth `> ⌊n/M⌋`. -/
theorem gadget_depth_linear {Δ : ℝ} (hΔ : 1 ≤ Δ) (hm : (m : ℝ) ≤ Δ * n)
    (hn : 720 * Mc Δ ≤ n) :
    ((univ.filter fun S : Wiring n m => ¬ ∀ (y : Fin m → Bool) (T : DTree (Port (goldK S y))),
        Separates T (gadgetCurr (goldK S y)) → n / Mc Δ < T.depth).card : ℝ) ≤
      128 * Kc Δ ^ 4 / n * Fintype.card (Wiring n m) := by
  have hK1 := one_le_Kc hΔ
  have hM : 64 * Kc Δ ^ 4 ≤ (Mc Δ : ℝ) := Nat.le_ceil _
  have hMpos : 1 ≤ Mc Δ := by
    have : (1 : ℝ) ≤ Mc Δ := by nlinarith [one_le_pow₀ (n := 4) hK1]
    exact_mod_cast this
  have hs : 64 * Kc Δ ^ 4 * ((n / Mc Δ : ℕ) : ℝ) ≤ n := by
    have : Mc Δ * (n / Mc Δ) ≤ n := Nat.mul_div_le n (Mc Δ)
    calc 64 * Kc Δ ^ 4 * ((n / Mc Δ : ℕ) : ℝ) ≤ Mc Δ * ((n / Mc Δ : ℕ) : ℝ) := by gcongr
      _ ≤ n := by exact_mod_cast this
  exact gadget_depth_random hΔ hm (by omega) hs

end Goldreich

/-! ## Examples -/

section Examples

/-- One variable, one constraint "`v = true`". -/
def oneTrue : CSP Unit Unit where
  con _ a := a ()
  vars _ := {()}
  local_ _ _ _ h := h () (Finset.mem_singleton_self ())

/-- Its gadget has an exact cover of all ports. -/
example : ∃ P, ExactCover (gadgetCurr oneTrue) univ P :=
  (exactCover_iff_sat oneTrue).2 ⟨fun _ => true, fun _ => rfl⟩

/-- One variable, constraints "`v = true`" and "`v = false`". -/
def contra : CSP Unit Bool where
  con j a := a () == j
  vars _ := {()}
  local_ _ α β h := by rw [h () (Finset.mem_singleton_self ())]

/-- Its arrow-of-time pair is disjoint. -/
example : Disjoint (arrowA (gadgetCurr contra)) (arrowB (gadgetCurr contra)) :=
  (arrow_disjoint_iff_unsat contra).2 fun ⟨z, hz⟩ => by
    have h1 := hz true
    have h2 := hz false
    simp only [contra] at h1 h2
    cases h : z () <;> simp_all

/-- It is 1-locally satisfiable, so every tree separating its pair has depth `> 1`. -/
example {T : DTree (Port contra)} (hT : Separates T (gadgetCurr contra)) : 1 < T.depth := by
  refine depth_gt_of_locallySat (fun S hS => ?_) hT
  rcases Finset.card_le_one_iff_subset_singleton.1 hS with ⟨j, hj⟩
  refine ⟨fun _ => j, fun i hi => ?_⟩
  have := hj hi
  simp only [mem_singleton] at this
  subst this
  simp [contra]

end Examples

end CspGadget
