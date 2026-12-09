import BraunSep
import BraunPort.GenericCNFSubspaceCriterion

/-! # Braun's generic criterion + our MN operator

Composes Braun's machine-checked `generic_CNF_subspace_criterion` (arXiv 2609.23015 v2, Theorem 9.1,
vendored in `BraunPort/` from the math-research repository of K. Braun, commit 8904bf09, MIT) with our MN separation
(`Frame.mn_separated`, `BraunSep.lean`).

**`braun_mn_bound`.** For any MN frame at degree `B = k·(max(2h+w,4h+1)+1)` and any finite
family `Good` of variable sets of size `≤ k` with empty MN support (`Sup s t = ∅`):
every Res(⊕) refutation DAG (Braun's `AffineDAG`, semantic rules) with `S` lines of a clause set
covered by width-`w` linear clauses `A j` whose clause polynomials are frame-local axioms has
  `#Good ≤ (3S + |J|) · C(n − h(k+1) − 1 + k, k)`.
No named hypothesis.  The lower bound on `#Good` is in `BraunDensity.lean`, the bridge
`ResLin → AffineDAG` and the assembly in `BraunResLin.lean`.
-/

set_option linter.unusedSectionVars false

open Finset MvPolynomial
open MathResearch.PolynomialCalculus

namespace PCLower

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- Braun's `Derives` from `booleanBase ∪ Ax` is our `PCDerivable Ax` (Boolean axioms built in). -/
theorem derives_to_pc [Nonempty σ] {Ax : Set (MvPolynomial σ (ZMod 2))} {B : ℕ} (hB : 2 ≤ B)
    {f : MvPolynomial σ (ZMod 2)} (h : Derives (booleanBase ∪ Ax) B f) : PCDerivable Ax B f := by
  induction h with
  | zero =>
    obtain ⟨i⟩ := ‹Nonempty σ›
    exact pc_zero (.bool i hB)
  | hyp hf hd =>
    rcases hf with ⟨v, rfl⟩ | hf
    · exact .bool v hB
    · exact .ax hf hd
  | add _ _ ih1 ih2 =>
    have := PCDerivable.lin (1 : ZMod 2) 1 ih1 ih2
    simpa using this
  | smul a _ ih =>
    have := PCDerivable.lin a 0 ih ih
    simpa using this
  | mul_var v _ hd ih => exact .mul v ih hd

/-! ## Multilinear monomials as `MvPolynomial`s -/

/-- The exponent of the multilinear monomial `∏_{v ∈ t} x_v`. -/
noncomputable def mexp (t : Finset σ) : σ →₀ ℕ := Finsupp.indicator t (fun _ _ => 1)

/-- The multilinear monomial `∏_{v ∈ t} x_v` over `𝔽₂`. -/
noncomputable def mmono (t : Finset σ) : MvPolynomial σ (ZMod 2) := monomial (mexp t) 1

theorem mexp_apply (t : Finset σ) (v : σ) : mexp t v = if v ∈ t then 1 else 0 := by
  simp [mexp, Finsupp.indicator_apply]

theorem mexp_support (t : Finset σ) : (mexp t).support = t := by
  ext v; simp [Finsupp.mem_support_iff, mexp_apply]

theorem mexp_inj : Function.Injective (mexp (σ := σ)) := fun a b h => by
  rw [← mexp_support a, h, mexp_support]

theorem ML_mmono (t : Finset σ) : ML (mmono t) = mono (ZMod 2) t := by
  rw [mmono, ML_monomial, mexp_support, one_smul]

theorem totalDegree_mmono (t : Finset σ) : (mmono t).totalDegree = t.card := by
  rw [mmono, totalDegree_monomial _ one_ne_zero, Finsupp.sum, mexp_support]
  rw [Finset.card_eq_sum_ones]
  refine sum_congr rfl fun v hv => ?_
  simp [mexp_apply, hv]

/-! ## The composed bound -/

/-- **Braun's criterion with the MN separated space.** -/
theorem braun_mn_bound [Nonempty σ] {ι κ J : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype J]
    (G : Frame σ ι κ) {δ : ℝ} {s : ℕ} (hδ : 0 < δ) (hs : 2 ≤ s)
    (hexp : ∀ T : Finset ι, T.card ≤ s → δ * T.card ≤ (G.bd T).card)
    (h k w : ℕ) (hh : 1 ≤ h) (hk : 1 ≤ k)
    (hD : ∀ X : Finset σ, X.card ≤ k * (max (2 * h + w) (4 * h + 1) + 1) →
      2 * ((G.nb X).card : ℝ) ≤ δ * s)
    (hvars : ∀ j, 2 * ((G.nb (G.vars j)).card : ℝ) ≤ δ * s)
    (Ax : Set (MvPolynomial σ (ZMod 2)))
    (hAx : ∀ f ∈ Ax, ∃ j, f.vars ⊆ G.vars j ∧
      ∀ α, G.con j α → MvPolynomial.eval (fun v => bval (ZMod 2) (α v)) f = 0)
    {S : ℕ} (I : Set (FiniteParityClause σ)) (C : Fin S → FiniteParityClause σ)
    (dag : AffineDAG I C) (finish : Fin S) (hempty : C finish = ∅)
    (A : J → FiniteParityClause σ) (hwidth : ∀ j, (A j).card ≤ w)
    (cover : ∀ D ∈ I, ∃ j, MathResearch.clauseEntails (A j) D)
    (hold : ∀ j, clauseFalsityPolynomial (A j) ∈ Ax)
    (Good : Finset (Finset σ)) (hGk : ∀ t ∈ Good, t.card ≤ k)
    (hGs : ∀ t ∈ Good, G.Sup s t = ∅) :
    Good.card ≤ (3 * S + Fintype.card J) * (Fintype.card σ - (h * (k + 1) + 1) + k).choose k := by
  classical
  set v : Good → MvPolynomial σ (ZMod 2) := fun t => mmono t.1 with hv
  set U : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2)) := Submodule.span (ZMod 2) (Set.range v)
  have hli : LinearIndependent (ZMod 2) v := by
    have h1 := (MvPolynomial.basisMonomials σ (ZMod 2)).linearIndependent.comp
      (fun t : Good => mexp t.1) (fun a b hab => Subtype.ext (mexp_inj hab))
    convert h1 using 1
    funext t
    simp [hv, mmono, MvPolynomial.coe_basisMonomials]
  have hrank : Module.finrank (ZMod 2) U = Good.card := by
    rw [finrank_span_eq_card hli, Fintype.card_coe]
  have hB2 : 2 ≤ k * (max (2 * h + w) (4 * h + 1) + 1) := by
    have : 4 * h + 1 ≤ max (2 * h + w) (4 * h + 1) := le_max_right _ _
    nlinarith
  have hdeg : ∀ p ∈ U, p.totalDegree ≤ k := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, rfl⟩ := hx
      simp only [hv]; rw [totalDegree_mmono]; exact hGk t.1 t.2
    | zero => simp
    | add x y _ _ ihx ihy => exact (totalDegree_add x y).trans (max_le ihx ihy)
    | smul a x _ ih => exact (totalDegree_smul_le a x).trans ih
  have hsep : ∀ f ∈ U, Derives (booleanBase ∪ Ax) (k * (max (2 * h + w) (4 * h + 1) + 1)) f →
      f = 0 := by
    intro f hf hder
    have hpc := derives_to_pc hB2 hder
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1 hf
    have hMLf : ML (∑ i, c i • v i) = ∑ i, c i • mono (ZMod 2) i.1 := by
      rw [map_sum]; refine sum_congr rfl fun i _ => ?_
      rw [map_smul, hv, ML_mmono]
    have hcoef : ∀ i : Good, ML (∑ i, c i • v i) i.1 = c i := by
      intro i
      rw [hMLf, Finset.sum_apply, sum_eq_single i]
      · simp [mono]
      · intro j _ hji
        have : j.1 ≠ i.1 := fun h => hji (Subtype.ext h)
        simp [mono, Ne.symm this]
      · simp
    have hgood : ∀ u, ML (∑ i, c i • v i) u ≠ 0 → G.Sup s u = ∅ := by
      intro u hu
      rw [hMLf, Finset.sum_apply] at hu
      obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hu
      have : i.1 = u := by
        by_contra hne
        simp [mono, Ne.symm hne] at hi
      exact this ▸ hGs i.1 i.2
    have h0 := G.mn_separated hδ hs hexp hD hvars hAx hpc hgood
    have hc : ∀ i, c i = 0 := fun i => by rw [← hcoef i, h0]; rfl
    simp [hc]
  have key := generic_CNF_subspace_criterion I C dag finish hempty A w hwidth cover
    (booleanBase ∪ Ax) Set.subset_union_left (fun j => Or.inr (hold j)) h k hh hk U hdeg hsep
  rwa [hrank] at key

end PCLower
