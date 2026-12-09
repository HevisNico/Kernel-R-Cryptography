import PCSubst

/-! # MN-separated spaces, the input to Braun's generic criterion

Braun (arXiv 2609.23015 v2, Theorem 9.1 = Lean `generic_CNF_subspace_criterion`) turns a space `U` of
degree-`≤ k` polynomials with `U ∩ Cons_B(old) = 0`, `B = k(max(2h+w,4h+1)+1)`, into the size bound
`dim U ≤ (3S+|J|)·C(v-h(k+1)-1+k, k)`.  This file proves the *separation* half for our objects:

* `R_kills_derivable`: Razborov's invariant, exposed (it is internal to `no_refutation_of_R`):
  an `R` with `h2`,`h3` kills `ML p` for every degree-`D` derivable `p`.
* `Frame.mn_R_kills`: under the MN hypotheses of `mn_no_refutation`, `Rop` kills every derivable
  line (the `h2`/`h3` parts of `mn_no_refutation`, copied).
* `Frame.Rop_fix`: `Sup s t = ∅ → Rop (mono t) = mono t` ("good" monomials are fixed).
* **`Frame.mn_separated`**: a derivable `p` whose multilinear part is supported on good monomials
  has `ML p = 0`.  So the span of good multilinear monomials meets `Cons_D` only in `0`.

The count of good monomials is in `BraunDensity.lean`; the bridge from `ResLin` to Braun's
`AffineDAG` and the assembly are in `BraunResLin.lean`.
-/

set_option linter.unusedSectionVars false

namespace PCLower

open Finset MvPolynomial

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {F : Type*} [Field F]

/-- Razborov's invariant (the `key` step of `no_refutation_of_R`), as a standalone lemma. -/
theorem R_kills_derivable {Ax : Set (MvPolynomial σ F)} {D : ℕ} (R : Pol σ F →ₗ[F] Pol σ F)
    (h2 : ∀ f ∈ Ax, f.totalDegree ≤ D → R (ML f) = 0)
    (h3 : ∀ t : Finset σ, t.card < D → ∀ x : σ,
      R (mulVar x (mono F t)) = R (mulVar x (R (mono F t))))
    {p : MvPolynomial σ F} (h : PCDerivable Ax D p) : R (ML p) = 0 := by
  induction h with
  | ax hp hd => exact h2 _ hp hd
  | bool i _ => rw [ML_bool, map_zero]
  | lin a b _ _ ih1 ih2 => simp [ih1, ih2]
  | @mul p i _ hd ih =>
    rw [ML_X_mul]
    by_cases hp : p = 0
    · subst hp; simp only [map_zero]; rw [← mulVarL_apply, map_zero, map_zero]
    have hdeg : p.totalDegree < D := by
      rw [totalDegree_mul_of_isDomain (X_ne_zero i) hp, totalDegree_X] at hd; omega
    set g := ML p
    have hg : g = ∑ t ∈ univ.filter (fun t : Finset σ => t.card < D), g t • mono F t := by
      conv_lhs => rw [pol_eq_sum g]
      rw [sum_filter]
      refine sum_congr rfl fun t _ => ?_
      split_ifs with h
      · rfl
      · have : g t = 0 := by
          by_contra hne; exact h (lt_of_le_of_lt (ML_support_card hne) hdeg)
        simp [this]
    have e1 : R (mulVar i g) = R (mulVar i (R g)) := by
      rw [hg]
      simp only [← mulVarL_apply, map_sum, map_smul]
      refine sum_congr rfl fun t ht => ?_
      rw [mulVarL_apply, mulVarL_apply, h3 t (mem_filter.1 ht).2 i]
    rw [e1, ih, ← mulVarL_apply, map_zero, map_zero]

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

namespace Frame

variable (G : Frame σ ι κ)

/-- Good monomials are fixed by `R`: modulo the ideal of the empty constraint set (all of
`{0,1}^σ`), a multilinear monomial is its own normal form. -/
theorem Rop_fix {s : ℕ} {t : Finset σ} (ht : G.Sup s t = ∅) :
    G.Rop F s (mono F t) = mono F t := by
  rw [Rop_mono, ht]
  have hmem := nf_sub_mem (G.Id F (∅ : Finset ι)) (mono F t)
  have h0 : mono F t - NF (G.Id F ∅) (mono F t) = 0 :=
    pol_unique _ fun α => hmem α (fun j hj => absurd hj (Finset.notMem_empty j))
  exact (sub_eq_zero.1 h0).symm

/-- Under the hypotheses of `mn_no_refutation`, `Rop` kills every degree-`D` derivable line. -/
theorem mn_R_kills {δ : ℝ} {s D : ℕ} (hδ : 0 < δ) (hs : 2 ≤ s)
    (hexp : ∀ T : Finset ι, T.card ≤ s → δ * T.card ≤ (G.bd T).card)
    (hD : ∀ X : Finset σ, X.card ≤ D → 2 * ((G.nb X).card : ℝ) ≤ δ * s)
    (hvars : ∀ j, 2 * ((G.nb (G.vars j)).card : ℝ) ≤ δ * s)
    {Ax : Set (MvPolynomial σ F)}
    (hAx : ∀ f ∈ Ax, ∃ j, f.vars ⊆ G.vars j ∧
      ∀ α, G.con j α → MvPolynomial.eval (fun v => bval F (α v)) f = 0)
    {p : MvPolynomial σ F} (hp : PCDerivable Ax D p) : G.Rop F s (ML p) = 0 := by
  refine R_kills_derivable (G.Rop F s) ?_ ?_ hp
  · -- `R` kills the axioms (copied from `mn_no_refutation`)
    intro f hf _
    obtain ⟨j, hfv, hfz⟩ := hAx f hf
    have hW := G.Sup_contained hδ hexp (hvars j)
    have hUs : (insert j (G.Sup s (G.vars j))).card ≤ s := by
      have := card_insert_le j (G.Sup s (G.vars j)); omega
    rw [G.Rop_eq_nf hδ hexp hUs fun u hu => ?_, nf_eq_zero_iff]
    · intro α hα
      rw [ev_ML]
      exact hfz α (hα j (mem_insert_self _ _))
    · have hsub : u ⊆ G.vars j := (ML_support_vars hu).trans hfv
      have : ((G.nb u).card : ℝ) ≤ (G.nb (G.vars j)).card := by
        exact_mod_cast card_le_card (G.nb_mono hsub)
      refine ⟨by linarith [hvars j], ?_⟩
      exact (G.Sup_mono hsub).trans (subset_insert _ _)
  · -- `R (x t) = R (x R(t))` (copied from `mn_no_refutation`)
    intro t ht x
    have hxt : 2 * ((G.nb (insert x t)).card : ℝ) ≤ δ * s :=
      hD _ ((card_insert_le x t).trans (by omega))
    obtain ⟨-, sB⟩ := G.Sup_contained hδ hexp hxt
    have hBs : (G.Sup s (insert x t)).card ≤ s := by omega
    set B := G.Sup s (insert x t)
    set g := NF (G.Id F (G.Sup s t)) (mono F t)
    have e1 : G.Rop F s (mulVar x (mono F t)) = NF (G.Id F B) (mulVar x (mono F t)) := by
      refine G.Rop_eq_nf hδ hexp hBs fun u hu => ?_
      rw [mulVar_mono] at hu
      have : u = insert x t := by by_contra h; simp [mono, h] at hu
      subst this
      exact ⟨hxt, subset_rfl⟩
    have e2 : G.Rop F s (mulVar x g) = NF (G.Id F B) (mulVar x g) := by
      refine G.Rop_eq_nf hδ hexp hBs fun w hw => ?_
      have hxw : x ∈ w := by by_contra h; simp [mulVar, h] at hw
      obtain ⟨u, hu, rfl⟩ : ∃ u, g u ≠ 0 ∧ insert x u = w := by
        by_cases h : g w = 0
        · refine ⟨w.erase x, ?_, insert_erase hxw⟩
          intro h'; simp [mulVar, hxw, h, h'] at hw
        · exact ⟨w, h, insert_eq_of_mem hxw⟩
      have hcard : (insert x u).card ≤ D :=
        (card_insert_le x u).trans (by have := nf_mono_card _ _ hu; omega)
      have hxu := hD _ hcard
      exact ⟨hxu, G.Sup_insert_subset hδ hexp x hxt hxu hu⟩
    rw [Rop_mono, e1, e2]
    exact (nf_mulVar_nf (G.Id_mono (G.Sup_mono (subset_insert x t)))
      (fun x f hf => mulVar_mem_Van x hf) x (mono F t)).symm

/-- **Separation.** Under the MN hypotheses at degree `D`, a derivable line whose multilinear
part lives on good monomials (`Sup s t = ∅`) has zero multilinear part. Hence the span of good
multilinear monomials meets `Cons_D(Ax)` only in `0`: the hypothesis `hsep` of Braun's
`generic_CNF_subspace_criterion`, once `D ≥ k(max(2h+w,4h+1)+1)`. -/
theorem mn_separated {δ : ℝ} {s D : ℕ} (hδ : 0 < δ) (hs : 2 ≤ s)
    (hexp : ∀ T : Finset ι, T.card ≤ s → δ * T.card ≤ (G.bd T).card)
    (hD : ∀ X : Finset σ, X.card ≤ D → 2 * ((G.nb X).card : ℝ) ≤ δ * s)
    (hvars : ∀ j, 2 * ((G.nb (G.vars j)).card : ℝ) ≤ δ * s)
    {Ax : Set (MvPolynomial σ F)}
    (hAx : ∀ f ∈ Ax, ∃ j, f.vars ⊆ G.vars j ∧
      ∀ α, G.con j α → MvPolynomial.eval (fun v => bval F (α v)) f = 0)
    {p : MvPolynomial σ F} (hp : PCDerivable Ax D p)
    (hgood : ∀ t, ML p t ≠ 0 → G.Sup s t = ∅) : ML p = 0 := by
  have hk := G.mn_R_kills hδ hs hexp hD hvars hAx hp
  have hfix : G.Rop F s (ML p) = ML p := by
    conv_lhs => rw [pol_eq_sum (ML p)]
    rw [map_sum]
    conv_rhs => rw [pol_eq_sum (ML p)]
    refine sum_congr rfl fun t _ => ?_
    by_cases ht : ML p t = 0
    · simp [ht]
    · rw [map_smul, G.Rop_fix (hgood t ht)]
  rw [← hfix, hk]

end Frame

/-- `ML` is injective on multilinear polynomials (every exponent `≤ 1`). -/
theorem eq_zero_of_ML_eq_zero {p : MvPolynomial σ F}
    (hml : ∀ s ∈ p.support, ∀ v, s v ≤ 1) (h : ML p = 0) : p = 0 := by
  ext s
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_contra hs
  have hsupp : s ∈ p.support := mem_support_iff.2 hs
  have h1 := congrFun h s.support
  rw [Pi.zero_apply, ML_apply, sum_eq_single s] at h1
  · simp at h1; exact hs h1
  · intro s' hs' hne
    split_ifs with heq
    · exfalso; apply hne
      ext v
      have a1 := hml s' hs' v
      have a2 := hml s hsupp v
      by_cases hv : v ∈ s.support
      · have hv' : v ∈ s'.support := heq ▸ hv
        have := Finsupp.mem_support_iff.1 hv
        have := Finsupp.mem_support_iff.1 hv'
        omega
      · have hv' : v ∉ s'.support := heq ▸ hv
        rw [Finsupp.notMem_support_iff] at hv hv'
        rw [hv, hv']
    · rfl
  · intro h'; exact absurd hsupp h'

end PCLower
