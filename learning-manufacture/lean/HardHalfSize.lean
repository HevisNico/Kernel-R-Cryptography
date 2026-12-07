import HardHalf
import Mathlib

/-! # Size–width for resolution (Ben-Sasson–Wigderson), on `HardHalf.Derivation`

The general (DAG-like) size–width relation of Ben-Sasson and Wigderson, proved for the
resolution-with-weakening system `HardHalf.Derivation` used in `HardHalf.lean`.

* `restrict_derivation`: restricting a derivation by a literal gives a derivation from the
  restricted axioms, line by line.
* `lift_insert`, `lift_use`: the two re-lifting steps of the BSW induction.
* **`bsw_size_width`**: let every axiom have width `≤ w₀ ≤ W`, `W ≤ 2N`, and let a refutation `l`
  mention at most `N` variables. If `|fat_W(l)| · (1 − W/(2N))^b < 1` (fat = width `> W`), then
  there is a refutation of width `≤ W + b`.
* **`size_of_width`**: contrapositive with `1 − x ≤ e^{−x}`: if every refutation has a clause of
  width `> W + b`, then every refutation has at least `exp(W·b/(2N))` distinct lines.
-/

namespace HardHalf

open Finset

section SizeWidth

variable {V : Type*} [DecidableEq V]

/-- The negation of a literal. -/
def lneg (p : V × Bool) : V × Bool := (p.1, !p.2)

omit [DecidableEq V] in
@[simp] theorem lneg_lneg (p : V × Bool) : lneg (lneg p) = p := by simp [lneg]

omit [DecidableEq V] in
theorem lneg_ne (p : V × Bool) : lneg p ≠ p := by
  intro h; have := congrArg Prod.snd h; cases hp : p.2 <;> simp [lneg, hp] at this

/-- The axioms restricted by setting literal `p` true: clauses containing `p` disappear, the
literal `¬p` is removed from the others. -/
def restrictAx (Ax : Set (Clause V)) (p : V × Bool) : Set (Clause V) :=
  {D | ∃ C ∈ Ax, p ∉ C ∧ D = C.erase (lneg p)}

/-- The variables mentioned by the lines of `l`. -/
def lineVars (l : List (Clause V)) : Finset V := l.toFinset.biUnion fun C => C.image Prod.fst

/-- The distinct fat lines (width `> W`) of `l`. -/
def fat (W : ℕ) (l : List (Clause V)) : Finset (Clause V) := l.toFinset.filter fun C => W < C.card

theorem mem_lineVars {l : List (Clause V)} {C : Clause V} (hC : C ∈ l) {x : V × Bool}
    (hx : x ∈ C) : x.1 ∈ lineVars l :=
  mem_biUnion.2 ⟨C, List.mem_toFinset.2 hC, mem_image.2 ⟨x, hx, rfl⟩⟩

/-- Restriction of a derivation by setting `p` true. -/
theorem restrict_derivation {Ax : Set (Clause V)} {l : List (Clause V)} (hd : Derivation Ax l)
    (p : V × Bool) :
    ∃ l', Derivation (restrictAx Ax p) l' ∧ (∀ D ∈ l, p ∉ D → D.erase (lneg p) ∈ l') ∧
      ∀ D' ∈ l', ∃ D ∈ l, p ∉ D ∧ D' = D.erase (lneg p) := by
  induction hd with
  | nil => exact ⟨[], Derivation.nil, by simp, by simp⟩
  | @ax l C _ hC ih =>
    obtain ⟨l', d', h1, h2⟩ := ih
    by_cases hp : p ∈ C
    · refine ⟨l', d', fun D hD hpD => ?_, fun D' hD' => ?_⟩
      · rcases List.mem_cons.1 hD with rfl | hD
        · exact absurd hp hpD
        · exact h1 D hD hpD
      · obtain ⟨D, hD, h⟩ := h2 D' hD'; exact ⟨D, List.mem_cons_of_mem _ hD, h⟩
    · refine ⟨C.erase (lneg p) :: l', Derivation.ax d' ⟨C, hC, hp, rfl⟩,
        fun D hD hpD => ?_, fun D' hD' => ?_⟩
      · rcases List.mem_cons.1 hD with rfl | hD
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h1 D hD hpD)
      · rcases List.mem_cons.1 hD' with rfl | hD'
        · exact ⟨C, List.mem_cons_self, hp, rfl⟩
        · obtain ⟨D, hD, h⟩ := h2 D' hD'; exact ⟨D, List.mem_cons_of_mem _ hD, h⟩
  | @res l C₁ C₂ v _ hC₁ hC₂ hv₁ hv₂ ih =>
    obtain ⟨l', d', h1, h2⟩ := ih
    set R := resolvent C₁ C₂ v with hR
    have lift2 : ∀ X : Clause V, ∀ D' ∈ l', ∃ D ∈ R :: l, p ∉ D ∧ D' = D.erase (lneg p) := by
      intro X D' hD'; obtain ⟨D, hD, h⟩ := h2 D' hD'; exact ⟨D, List.mem_cons_of_mem _ hD, h⟩
    by_cases hp : p ∈ R
    · refine ⟨l', d', fun D hD hpD => ?_, lift2 R⟩
      rcases List.mem_cons.1 hD with rfl | hD
      · exact absurd hp hpD
      · exact h1 D hD hpD
    have sub1 : C₁.erase (v, true) ⊆ R := fun x hx => mem_union_left _ hx
    have sub2 : C₂.erase (v, false) ⊆ R := fun x hx => mem_union_right _ hx
    -- produce the new line `R.erase (lneg p)` and close the invariants
    suffices hnew : Derivation (restrictAx Ax p) (R.erase (lneg p) :: l') by
      refine ⟨R.erase (lneg p) :: l', hnew, fun D hD hpD => ?_, fun D' hD' => ?_⟩
      · rcases List.mem_cons.1 hD with rfl | hD
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h1 D hD hpD)
      · rcases List.mem_cons.1 hD' with rfl | hD'
        · exact ⟨R, List.mem_cons_self, hp, rfl⟩
        · exact lift2 R D' hD'
    obtain ⟨pv, pb⟩ := p
    by_cases hv : pv = v
    · subst hv
      cases pb
      · -- p = (v,false) ∈ C₂; C₁ survives
        have hp1 : (pv, false) ∉ C₁ := fun h => hp (sub1 (mem_erase.2 ⟨by simp, h⟩))
        have := h1 C₁ hC₁ hp1
        refine Derivation.weak d' this ?_
        exact erase_subset_erase _ sub1 |>.trans' (by
          intro x hx
          simp only [lneg, Bool.not_false, mem_erase] at hx ⊢
          exact ⟨hx.1, hx.1, hx.2⟩)
      · have hp2 : (pv, true) ∉ C₂ := fun h => hp (sub2 (mem_erase.2 ⟨by simp, h⟩))
        have := h1 C₂ hC₂ hp2
        refine Derivation.weak d' this ?_
        intro x hx
        simp only [lneg, Bool.not_true, mem_erase] at hx ⊢
        exact ⟨hx.1, sub2 (mem_erase.2 hx)⟩
    · have hp1 : (pv, pb) ∉ C₁ := fun h =>
        hp (sub1 (mem_erase.2 ⟨fun e => hv (congrArg Prod.fst e), h⟩))
      have hp2 : (pv, pb) ∉ C₂ := fun h =>
        hp (sub2 (mem_erase.2 ⟨fun e => hv (congrArg Prod.fst e), h⟩))
      have hq1 : (v, true) ≠ lneg (pv, pb) := fun e => hv (congrArg Prod.fst e).symm
      have hq2 : (v, false) ≠ lneg (pv, pb) := fun e => hv (congrArg Prod.fst e).symm
      have hres := Derivation.res (Ax := restrictAx Ax (pv, pb)) v d' (h1 C₁ hC₁ hp1)
        (h1 C₂ hC₂ hp2) (mem_erase.2 ⟨hq1, hv₁⟩) (mem_erase.2 ⟨hq2, hv₂⟩)
      have e : resolvent (C₁.erase (lneg (pv, pb))) (C₂.erase (lneg (pv, pb))) v =
          R.erase (lneg (pv, pb)) := by
        ext x; simp only [hR, resolvent, mem_union, mem_erase]; tauto
      rw [e] at hres; exact hres
  | @weak l C D _ hC hCD ih =>
    obtain ⟨l', d', h1, h2⟩ := ih
    have lift2 : ∀ D' ∈ l', ∃ E ∈ D :: l, p ∉ E ∧ D' = E.erase (lneg p) := by
      intro D' hD'; obtain ⟨E, hE, h⟩ := h2 D' hD'; exact ⟨E, List.mem_cons_of_mem _ hE, h⟩
    by_cases hp : p ∈ D
    · refine ⟨l', d', fun E hE hpE => ?_, lift2⟩
      rcases List.mem_cons.1 hE with rfl | hE
      · exact absurd hp hpE
      · exact h1 E hE hpE
    · have hpC : p ∉ C := fun h => hp (hCD h)
      refine ⟨D.erase (lneg p) :: l', Derivation.weak d' (h1 C hC hpC)
        (erase_subset_erase _ hCD), fun E hE hpE => ?_, fun D' hD' => ?_⟩
      · rcases List.mem_cons.1 hE with rfl | hE
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h1 E hE hpE)
      · rcases List.mem_cons.1 hD' with rfl | hD'
        · exact ⟨D, List.mem_cons_self, hp, rfl⟩
        · exact lift2 D' hD'

theorem resolvent_insert (C₁ C₂ : Clause V) (v : V) (q : V × Bool) :
    resolvent (insert q C₁) (insert q C₂) v = insert q (resolvent C₁ C₂ v) := by
  ext x
  simp only [resolvent, mem_union, mem_erase, mem_insert]
  constructor
  · rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩) <;> tauto
  · rintro (rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · by_cases h : x = (v, true)
      · right; exact ⟨by rw [h]; simp, Or.inl rfl⟩
      · left; exact ⟨h, Or.inl rfl⟩
    · exact Or.inl ⟨h1, Or.inr h2⟩
    · exact Or.inr ⟨h1, Or.inr h2⟩

/-- Re-lifting a derivation from `Ax|_{p=1}` by adding back the literal `¬p`. -/
theorem lift_insert {Ax : Set (Clause V)} (p : V × Bool) {l : List (Clause V)}
    (hd : Derivation (restrictAx Ax p) l) :
    ∃ l₃, Derivation Ax l₃ ∧ (∀ D ∈ l, insert (lneg p) D ∈ l₃) ∧
      ∀ D ∈ l₃, (∃ D₀ ∈ l, D = insert (lneg p) D₀) ∨ D ∈ Ax := by
  induction hd with
  | nil => exact ⟨[], Derivation.nil, by simp, by simp⟩
  | @ax l C' _ hC ih =>
    obtain ⟨l₃, d, h1, h2⟩ := ih
    obtain ⟨C, hCA, -, rfl⟩ := hC
    refine ⟨insert (lneg p) (C.erase (lneg p)) :: C :: l₃,
      Derivation.weak (Derivation.ax d hCA) List.mem_cons_self (insert_erase_subset _ _),
      fun D hD => ?_, fun D hD => ?_⟩
    · rcases List.mem_cons.1 hD with rfl | hD
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h1 D hD))
    · rcases List.mem_cons.1 hD with rfl | hD
      · exact Or.inl ⟨_, List.mem_cons_self, rfl⟩
      rcases List.mem_cons.1 hD with rfl | hD
      · exact Or.inr hCA
      rcases h2 D hD with ⟨D₀, h, e⟩ | h
      · exact Or.inl ⟨D₀, List.mem_cons_of_mem _ h, e⟩
      · exact Or.inr h
  | @res l C₁ C₂ v _ hC₁ hC₂ hv₁ hv₂ ih =>
    obtain ⟨l₃, d, h1, h2⟩ := ih
    have := Derivation.res v d (h1 C₁ hC₁) (h1 C₂ hC₂) (mem_insert_of_mem hv₁)
      (mem_insert_of_mem hv₂)
    rw [resolvent_insert] at this
    refine ⟨_, this, fun D hD => ?_, fun D hD => ?_⟩
    · rcases List.mem_cons.1 hD with rfl | hD
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h1 D hD)
    · rcases List.mem_cons.1 hD with rfl | hD
      · exact Or.inl ⟨_, List.mem_cons_self, rfl⟩
      rcases h2 D hD with ⟨D₀, h, e⟩ | h
      · exact Or.inl ⟨D₀, List.mem_cons_of_mem _ h, e⟩
      · exact Or.inr h
  | @weak l C D _ hC hCD ih =>
    obtain ⟨l₃, d, h1, h2⟩ := ih
    refine ⟨_, Derivation.weak d (h1 C hC) (insert_subset_insert _ hCD), fun E hE => ?_,
      fun E hE => ?_⟩
    · rcases List.mem_cons.1 hE with rfl | hE
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h1 E hE)
    · rcases List.mem_cons.1 hE with rfl | hE
      · exact Or.inl ⟨_, List.mem_cons_self, rfl⟩
      rcases h2 E hE with ⟨D₀, h, e⟩ | h
      · exact Or.inl ⟨D₀, List.mem_cons_of_mem _ h, e⟩
      · exact Or.inr h

/-- Replaying a derivation from `G` inside a derivation from `Ax`, when every axiom of `G` can be
appended (with a few auxiliary lines of width `≤ w`) to any extension of `l₁`. -/
theorem lift_use {Ax G : Set (Clause V)} {l₁ : List (Clause V)} {w : ℕ}
    (hG : ∀ C ∈ G, ∀ l, Derivation Ax l → (∀ D ∈ l₁, D ∈ l) →
      ∃ e : List (Clause V), Derivation Ax (C :: (e ++ l)) ∧ ∀ D ∈ e, D.card ≤ w)
    (h₁ : Derivation Ax l₁) {l₂ : List (Clause V)} (hd : Derivation G l₂) :
    ∃ l₃, Derivation Ax (l₃ ++ l₁) ∧ (∀ D ∈ l₂, D ∈ l₃) ∧ ∀ D ∈ l₃, D ∈ l₂ ∨ D.card ≤ w := by
  induction hd with
  | nil => exact ⟨[], h₁, by simp, by simp⟩
  | @ax l C _ hC ih =>
    obtain ⟨l₃, d, i1, i2⟩ := ih
    obtain ⟨e, de, he⟩ := hG C hC (l₃ ++ l₁) d (fun D hD => List.mem_append_right _ hD)
    refine ⟨C :: (e ++ l₃), by simpa using de, fun D hD => ?_, fun D hD => ?_⟩
    · rcases List.mem_cons.1 hD with rfl | hD
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (i1 D hD))
    · rcases List.mem_cons.1 hD with rfl | hD
      · exact Or.inl List.mem_cons_self
      rcases List.mem_append.1 hD with hD | hD
      · exact Or.inr (he D hD)
      rcases i2 D hD with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr h
  | @res l C₁ C₂ v _ hC₁ hC₂ hv₁ hv₂ ih =>
    obtain ⟨l₃, d, i1, i2⟩ := ih
    refine ⟨resolvent C₁ C₂ v :: l₃, Derivation.res v d (List.mem_append_left _ (i1 _ hC₁))
      (List.mem_append_left _ (i1 _ hC₂)) hv₁ hv₂, fun D hD => ?_, fun D hD => ?_⟩
    · rcases List.mem_cons.1 hD with rfl | hD
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (i1 D hD)
    · rcases List.mem_cons.1 hD with rfl | hD
      · exact Or.inl List.mem_cons_self
      rcases i2 D hD with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr h
  | @weak l C D _ hC hCD ih =>
    obtain ⟨l₃, d, i1, i2⟩ := ih
    refine ⟨D :: l₃, Derivation.weak d (List.mem_append_left _ (i1 _ hC)) hCD,
      fun E hE => ?_, fun E hE => ?_⟩
    · rcases List.mem_cons.1 hE with rfl | hE
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (i1 E hE)
    · rcases List.mem_cons.1 hE with rfl | hE
      · exact Or.inl List.mem_cons_self
      rcases i2 E hE with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr h


/-- Pigeonhole: some literal occurs in a `W/(2|vars|)` fraction of the fat lines. -/
theorem exists_heavy_literal {l : List (Clause V)} {W : ℕ} (hne : (fat W l).Nonempty) :
    ∃ p : V × Bool, p.1 ∈ lineVars l ∧
      W * (fat W l).card ≤ ((fat W l).filter (p ∈ ·)).card * (2 * (lineVars l).card) := by
  classical
  set F := fat W l
  set L : Finset (V × Bool) := lineVars l ×ˢ (univ : Finset Bool)
  have hL : L.card = 2 * (lineVars l).card := by simp [L, card_product, mul_comm]
  have hsub : ∀ C ∈ F, C ⊆ L := by
    intro C hC x hx
    have hCl : C ∈ l := List.mem_toFinset.1 (mem_filter.1 hC).1
    exact mem_product.2 ⟨mem_lineVars hCl hx, mem_univ _⟩
  have hsum : ∑ p ∈ L, (F.filter (p ∈ ·)).card = ∑ C ∈ F, C.card := by
    simp_rw [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun C hC => ?_
    rw [← card_filter, filter_mem_eq_inter, inter_eq_right.2 (hsub C hC)]
  have hlow : W * F.card ≤ ∑ C ∈ F, C.card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun C hC => (mem_filter.1 hC).2.le
  by_contra hcon
  push Not at hcon
  obtain ⟨C, hC⟩ := hne
  have hLne : L.Nonempty := by
    obtain ⟨x, hx⟩ : C.Nonempty := card_pos.1 (by have := (mem_filter.1 hC).2; omega)
    exact ⟨x, hsub C hC hx⟩
  have hlt : ∑ p ∈ L, (F.filter (p ∈ ·)).card * L.card < ∑ p ∈ L, W * F.card :=
    sum_lt_sum_of_nonempty hLne fun p hp => by
      rw [hL]; exact hcon p (mem_product.1 hp).1
  rw [← sum_mul, hsum, sum_const, smul_eq_mul] at hlt
  have := Nat.mul_le_mul_right L.card hlow
  nlinarith

/-- Axioms of `Ax|_{¬p=1}` are derivable from `Ax` in at most two lines once `{¬p}` is available. -/
theorem axioms_of_unit {Ax : Set (Clause V)} {p : V × Bool} {l₁ : List (Clause V)} {w w₀ : ℕ}
    (hw : w₀ ≤ w) (hAx : ∀ C ∈ Ax, C.card ≤ w₀) (hunit : {lneg p} ∈ l₁) :
    ∀ C ∈ restrictAx Ax (lneg p), ∀ l, Derivation Ax l → (∀ D ∈ l₁, D ∈ l) →
      ∃ e : List (Clause V), Derivation Ax (C :: (e ++ l)) ∧ ∀ D ∈ e, D.card ≤ w := by
  rintro _ ⟨C₀, hC₀, -, rfl⟩ l hd hl
  rw [lneg_lneg]
  by_cases hp : p ∈ C₀
  · refine ⟨[C₀], ?_, by simpa using (hAx C₀ hC₀).trans hw⟩
    have d0 : Derivation Ax (C₀ :: l) := Derivation.ax hd hC₀
    have hu : {lneg p} ∈ C₀ :: l := List.mem_cons_of_mem _ (hl _ hunit)
    obtain ⟨pv, pb⟩ := p
    cases pb
    · have := Derivation.res pv d0 hu List.mem_cons_self (by simp [lneg]) hp
      have e : resolvent {lneg (pv, false)} C₀ pv = C₀.erase (pv, false) := by
        simp [resolvent, lneg]
      rw [e] at this; simpa using this
    · have := Derivation.res pv d0 List.mem_cons_self hu hp (by simp [lneg])
      have e : resolvent C₀ {lneg (pv, true)} pv = C₀.erase (pv, true) := by
        simp [resolvent, lneg]
      rw [e] at this; simpa using this
  · refine ⟨[], ?_, by simp⟩
    rw [erase_eq_of_notMem hp]
    exact Derivation.ax hd hC₀

/-- **Ben-Sasson–Wigderson size–width relation (general resolution).** Let every axiom have width
`≤ w₀ ≤ W ≤ 2N`, and let `l` be a refutation mentioning at most `N` variables whose number of
distinct fat lines (width `> W`) satisfies `|fat| · (1 − W/(2N))^b < 1`. Then `Ax` has a
refutation all of whose lines have width `≤ W + b`. -/
theorem bsw_size_width {N W w₀ : ℕ} (hW : w₀ ≤ W) (hWN : W ≤ 2 * N) (b : ℕ) :
    ∀ (n : ℕ) (Ax : Set (Clause V)) (l : List (Clause V)), (∀ C ∈ Ax, C.card ≤ w₀) →
      Derivation Ax l → (∅ : Clause V) ∈ l → (lineVars l).card ≤ n → n ≤ N →
      ((fat W l).card : ℝ) * (1 - W / (2 * N : ℝ)) ^ b < 1 →
      ∃ l', Derivation Ax l' ∧ (∅ : Clause V) ∈ l' ∧ ∀ D ∈ l', D.card ≤ W + b := by
  have hq0 : (0:ℝ) ≤ 1 - W / (2 * N : ℝ) := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [sub_nonneg, div_le_one (by positivity)]; exact_mod_cast hWN
  have triv : ∀ (Ax : Set (Clause V)) (l : List (Clause V)) (c : ℕ), Derivation Ax l →
      (∅ : Clause V) ∈ l → fat W l = ∅ →
      ∃ l', Derivation Ax l' ∧ (∅ : Clause V) ∈ l' ∧ ∀ D ∈ l', D.card ≤ W + c := by
    intro Ax l c hd hb hf
    refine ⟨l, hd, hb, fun D hD => ?_⟩
    by_contra h
    have : D ∈ fat W l := mem_filter.2 ⟨List.mem_toFinset.2 hD, by omega⟩
    rw [hf] at this; simp at this
  induction b with
  | zero =>
    intro n Ax l _ hd hb _ _ hf
    apply triv Ax l 0 hd hb
    rw [pow_zero, mul_one] at hf
    have : (fat W l).card < 1 := by exact_mod_cast hf
    exact card_eq_zero.1 (by omega)
  | succ b ihb =>
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
    intro Ax l hAx hd hb hvn hnN hf
    rcases (fat W l).eq_empty_or_nonempty with he | hne
    · exact triv Ax l _ hd hb he
    obtain ⟨p, hpv, hheavy⟩ := exists_heavy_literal hne
    have hv1 : 1 ≤ (lineVars l).card := card_pos.2 ⟨_, hpv⟩
    have hN : 0 < N := by omega
    set q : ℝ := 1 - W / (2 * N : ℝ) with hq
    have hAxr : ∀ r, ∀ C ∈ restrictAx Ax r, C.card ≤ w₀ := by
      rintro r _ ⟨C, hC, -, rfl⟩; exact (card_erase_le).trans (hAx C hC)
    -- branch 1: set `p` true; the fat lines containing `p` disappear
    obtain ⟨l', d', i1, i2⟩ := restrict_derivation hd p
    have hfat' : (fat W l').card ≤ ((fat W l).filter (p ∉ ·)).card := by
      refine (card_le_card (t := ((fat W l).filter (p ∉ ·)).image fun D => D.erase (lneg p))
        ?_).trans card_image_le
      intro D' hD'
      obtain ⟨hD'l, hw⟩ := mem_filter.1 hD'
      obtain ⟨D, hD, hpD, rfl⟩ := i2 D' (List.mem_toFinset.1 hD'l)
      exact mem_image.2 ⟨D, mem_filter.2 ⟨mem_filter.2 ⟨List.mem_toFinset.2 hD,
        lt_of_lt_of_le hw card_erase_le⟩, hpD⟩, rfl⟩
    have hsplit := card_filter_add_card_filter_not (s := fat W l) (p ∈ ·)
    have hreal : ((fat W l').card : ℝ) ≤ (fat W l).card * q := by
      have h1 : ((fat W l').card : ℝ) + ((fat W l).filter (p ∈ ·)).card ≤ (fat W l).card := by
        exact_mod_cast (show (fat W l').card + ((fat W l).filter (p ∈ ·)).card ≤ (fat W l).card
          by omega)
      have h2 : (W : ℝ) * (fat W l).card ≤ ((fat W l).filter (p ∈ ·)).card * (2 * N) := by
        exact_mod_cast hheavy.trans (Nat.mul_le_mul_left _ (by omega))
      have h3 : (fat W l).card * (W : ℝ) / (2 * N) ≤ ((fat W l).filter (p ∈ ·)).card := by
        rw [div_le_iff₀ (by positivity)]; linarith
      rw [hq, mul_sub, mul_one, mul_div_assoc']
      linarith
    have hf' : ((fat W l').card : ℝ) * q ^ b < 1 :=
      calc _ ≤ (fat W l).card * q * q ^ b := mul_le_mul_of_nonneg_right hreal (pow_nonneg hq0 _)
        _ = (fat W l).card * q ^ (b + 1) := by ring
        _ < 1 := hf
    have hv' : (lineVars l').card ≤ n := by
      refine (card_le_card ?_).trans hvn
      intro x hx
      obtain ⟨D', hD', hx'⟩ := mem_biUnion.1 hx
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx'
      obtain ⟨D, hD, -, rfl⟩ := i2 D' (List.mem_toFinset.1 hD')
      exact mem_lineVars hD (mem_of_mem_erase hy)
    obtain ⟨l₁, d₁, b₁, w₁⟩ := ihb n (restrictAx Ax p) l' (hAxr p) d'
      (by simpa using i1 ∅ hb (by simp)) hv' hnN hf'
    obtain ⟨l₃, d₃, j1, j2⟩ := lift_insert p d₁
    -- branch 2: set `p` false; one variable fewer
    obtain ⟨l'', d'', k1, k2⟩ := restrict_derivation hd (lneg p)
    have hfat'' : (fat W l'').card ≤ (fat W l).card := by
      refine (card_le_card (t := (fat W l).image fun D => D.erase p) ?_).trans card_image_le
      intro D' hD'
      obtain ⟨hD'l, hw⟩ := mem_filter.1 hD'
      obtain ⟨D, hD, -, rfl⟩ := k2 D' (List.mem_toFinset.1 hD'l)
      refine mem_image.2 ⟨D, mem_filter.2 ⟨List.mem_toFinset.2 hD,
        lt_of_lt_of_le hw card_erase_le⟩, by simp⟩
    have hv'' : (lineVars l'').card < n := by
      have hsub : lineVars l'' ⊆ (lineVars l).erase p.1 := by
        intro x hx
        obtain ⟨D', hD', hx'⟩ := mem_biUnion.1 hx
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hx'
        obtain ⟨D, hD, hnp, rfl⟩ := k2 D' (List.mem_toFinset.1 hD')
        rw [lneg_lneg] at hy
        refine mem_erase.2 ⟨fun e => ?_, mem_lineVars hD (mem_of_mem_erase hy)⟩
        obtain ⟨hyp, hyD⟩ := mem_erase.1 hy
        obtain ⟨y1, y2⟩ := y
        obtain ⟨p1, p2⟩ := p
        simp only at e; subst e
        cases y2 <;> cases p2 <;> simp_all [lneg]
      have := card_le_card hsub
      rw [card_erase_of_mem hpv] at this
      omega
    have hf'' : ((fat W l'').card : ℝ) * q ^ (b + 1) < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hfat'')
        (pow_nonneg hq0 _)) hf
    obtain ⟨l₂, d₂, b₂, w₂⟩ := ihn _ hv'' (restrictAx Ax (lneg p)) l'' (hAxr _) d''
      (by simpa using k1 ∅ hb (by simp)) le_rfl (by omega) hf''
    -- combine
    have hunit : {lneg p} ∈ l₃ := by simpa using j1 ∅ b₁
    obtain ⟨l₄, d₄, m1, m2⟩ := lift_use (axioms_of_unit (w := W + (b + 1)) (by omega) hAx hunit)
      d₃ d₂
    refine ⟨l₄ ++ l₃, d₄, List.mem_append_left _ (m1 _ b₂), fun D hD => ?_⟩
    rcases List.mem_append.1 hD with hD | hD
    · rcases m2 D hD with h | h
      · exact w₂ D h
      · exact h
    · rcases j2 D hD with ⟨D₀, h, rfl⟩ | h
      · exact (card_insert_le _ _).trans (by have := w₁ D₀ h; omega)
      · have := hAx D h; omega

/-- **Size from width.** If every refutation of `Ax` (axioms of width `≤ w₀ ≤ W ≤ 2N`) contains a
clause of width `> W + b`, then every refutation mentioning at most `N` variables has at least
`exp(W·b/(2N))` distinct (fat) lines. -/
theorem size_of_width {N W w₀ b : ℕ} (hW : w₀ ≤ W) (hWN : W ≤ 2 * N)
    {Ax : Set (Clause V)} (hAx : ∀ C ∈ Ax, C.card ≤ w₀)
    (hwide : ∀ l, Derivation Ax l → (∅ : Clause V) ∈ l → ∃ D ∈ l, W + b < D.card)
    {l : List (Clause V)} (hd : Derivation Ax l) (hb : (∅ : Clause V) ∈ l)
    (hN : (lineVars l).card ≤ N) :
    Real.exp ((W : ℝ) * b / (2 * N)) ≤ (fat W l).card := by
  set x : ℝ := (W : ℝ) / (2 * N) with hx
  have hq0 : (0:ℝ) ≤ 1 - x := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [hx]
    · rw [hx, sub_nonneg, div_le_one (by positivity)]; exact_mod_cast hWN
  have hfat : (1 : ℝ) ≤ (fat W l).card * (1 - x) ^ b := by
    by_contra h
    push Not at h
    obtain ⟨l', d', b', w'⟩ := bsw_size_width hW hWN b N Ax l hAx hd hb hN le_rfl h
    obtain ⟨D, hD, hDw⟩ := hwide l' d' b'
    have := w' D hD; omega
  have hqe : (1 - x) ^ b ≤ Real.exp (-(x * b)) := by
    calc (1 - x) ^ b ≤ Real.exp (-x) ^ b :=
          pow_le_pow_left₀ hq0 (by linarith [Real.add_one_le_exp (-x)]) b
      _ = Real.exp (-(x * b)) := by rw [← Real.exp_nat_mul]; ring_nf
  have h1 : (1 : ℝ) ≤ (fat W l).card * Real.exp (-(x * b)) :=
    hfat.trans (mul_le_mul_of_nonneg_left hqe (by positivity))
  have h2 : Real.exp (x * b) * Real.exp (-(x * b)) = 1 := by rw [← Real.exp_add]; simp
  have e : (W : ℝ) * b / (2 * N) = x * b := by rw [hx]; ring
  rw [e]
  nlinarith [Real.exp_pos (x * b), Real.exp_pos (-(x * b))]

theorem fat_card_le_length (W : ℕ) (l : List (Clause V)) : (fat W l).card ≤ l.length :=
  (card_filter_le _ _).trans (List.toFinset_card_le l)

end SizeWidth

/-! ## The learner: size lower bound for certifying non-forgeability -/

section GoldSize

open OrderNecessity OrderNecessity.GoldLocal

theorem lineVars_card_le {n : ℕ} (l : List (Clause (Fin n))) : (lineVars l).card ≤ n :=
  (card_le_univ _).trans (by simp)

/-- **Size lower bound for certifying non-forgeability (expanding wiring).** Under the hypotheses
of `gold_width_lower_bound` (injective tuples, linear-position boundary expansion with parameters
`s, e`), for every target `y` and every axiom set whose clauses have width `≤ w₀` and each follow
from one output constraint (e.g. the canonical CNF, `w₀ = 5`): if `w₀ ≤ W`, `W ≤ 2n` and
`W + b < e`, every resolution refutation has at least `exp(W·b/(2n))` distinct lines. -/
theorem gold_size_lower_bound {n m : ℕ} {S : Fin m → Fin 5 → Fin n}
    (hinj : ∀ j, Function.Injective (S j))
    {y : Fin m → Bool} {s e : ℕ} (hs : 1 ≤ s)
    (hpeel : ∀ T : Finset (Fin m), T.card ≤ s → T.Nonempty →
      ∃ j ∈ T, ∃ k : Fin 5, k.val < 3 ∧ ∀ j' ∈ T, j' ≠ j → S j k ∉ univ.image (S j'))
    (hexp : ∀ T : Finset (Fin m), s / 2 < T.card → T.card ≤ s →
      ∃ B : Finset (Fin n), e ≤ B.card ∧ ∀ v ∈ B, ∃ j ∈ T, ∃ k : Fin 5, k.val < 3 ∧
        S j k = v ∧ ∀ j' ∈ T, j' ≠ j → v ∉ univ.image (S j'))
    {Ax : Set (Clause (Fin n))} (hAx : ∀ C ∈ Ax, (goldCSP (fun _ => xorAnd) S y).Imp C 1)
    {w₀ W b : ℕ} (hw : ∀ C ∈ Ax, C.card ≤ w₀) (hW : w₀ ≤ W) (hWn : W ≤ 2 * n) (hWb : W + b < e)
    {l : List (Clause (Fin n))} (hd : Derivation Ax l) (hbot : (∅ : Clause (Fin n)) ∈ l) :
    Real.exp ((W : ℝ) * b / (2 * n)) ≤ l.length := by
  have := size_of_width (N := n) (b := b) hW hWn hw (fun l' d' b' => by
      obtain ⟨D, hD, h⟩ := gold_width_lower_bound hinj hs hpeel hexp hAx d' b'
      exact ⟨D, hD, by omega⟩) hd hbot (lineVars_card_le l)
  exact this.trans (Nat.cast_le.2 (fat_card_le_length W l))

end GoldSize

end HardHalf
