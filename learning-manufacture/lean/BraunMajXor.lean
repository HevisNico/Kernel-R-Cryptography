import BraunMain
import MajXorRandom

/-! # Unconditional Res(⊕) lower bounds for the MAJ5∘XOR₃ learner (extended CNF)

The learner's extended CNF `extCNF 3 S y` lives on `n + 5m` variables (`x` and the block
parities `z`). We substitute `z_{j,t} := ⊕ block t of S j` at the Res(⊕) level:

* `xsub S`: the linear map `x ↦ (x, block parities)`; `xsub_bv`: on Boolean points it is the
  honest witness `extend`.
* **`resLin_ext_pullback`** (L3): a `ResLin` refutation of `extCNF 3 S y` with `ℓ` lines gives
  an `AffineDAG` over the `x` variables with `ℓ` lines, whose initial clauses are pullbacks of
  extended clauses: the check clauses become tautologies, the main clauses become width-5 parity
  clauses `extA` of MAJ5∘XOR₃ (`extA_hAx`: frame-local for Lemma G's 15-ary frame).
* **`resLin_ext_braun_expanding`** and **`resLin_ext_braun_random`**: the analogues of
  `resLin_braun_expanding` / `resLin_braun_random` for the extended CNF.
-/

set_option linter.unusedSectionVars false

namespace MajXor

open Finset HardHalf PCLower MathResearch.PolynomialCalculus

variable {n m : ℕ}

/-! ## Index-form DAGs -/

/-- A family of clauses in which each is initial or implied by two earlier ones is an
`AffineDAG`. -/
theorem affineDAG_of_index {σ : Type} [Fintype σ] {S : ℕ} (I : Set (FiniteParityClause σ))
    (C : Fin S → FiniteParityClause σ)
    (h : ∀ i, C i ∈ I ∨ ∃ a < i, ∃ b < i, ∀ x, MathResearch.clauseHolds (C a) x →
      MathResearch.clauseHolds (C b) x → MathResearch.clauseHolds (C i) x) :
    Nonempty (AffineDAG I C) := by
  refine ⟨⟨fun i => ?_⟩⟩
  by_cases hI : C i ∈ I
  · exact .initial hI
  · have hex := (h i).resolve_left hI
    have ha := Classical.choose_spec hex
    have hb := Classical.choose_spec ha.2
    exact .binary _ _ ha.1 hb.1 hb.2

/-- The index form of a `ResLin` refutation. -/
theorem resLin_index {N : ℕ} {Ax : Set (Clause (Fin N))} {l : List (LinClause N)}
    (h : ResLin Ax l) (hbot : (∅ : LinClause N) ∈ l) :
    ∃ C : Fin l.length → FiniteParityClause (Fin N),
      (∀ i, C i ∈ dagInit Ax ∨ ∃ a < i, ∃ b < i, ∀ x, MathResearch.clauseHolds (C a) x →
        MathResearch.clauseHolds (C b) x → MathResearch.clauseHolds (C i) x) ∧
      ∃ finish, C finish = ∅ := by
  have hidx := semDer_index (semDer_of_resLin h)
  have hlen : l.reverse.length = l.length := List.length_reverse
  refine ⟨fun i => linCl (l.reverse[i.1]'(by rw [hlen]; exact i.2)), fun i => ?_, ?_⟩
  · have hi : i.1 < l.reverse.length := by rw [hlen]; exact i.2
    rcases hidx i.1 hi with h1 | ⟨a, hai, b, hbi, hab⟩
    · exact Or.inl h1
    · exact Or.inr ⟨⟨a, by omega⟩, hai, ⟨b, by omega⟩, hbi, fun x => hab _ _ x⟩
  · obtain ⟨i, hi, he⟩ := List.getElem_of_mem (List.mem_reverse.2 hbot)
    refine ⟨⟨i, by rw [← hlen]; exact hi⟩, ?_⟩
    simp only [he, linCl_empty]

/-! ## The substitution `z ↦ block parities` -/

/-- The coordinates of the substitution: `x_i ↦ x_i`, `z_{j,t} ↦ ∑_{i<3} x_{S j (bpos t i)}`. -/
noncomputable def xcoord (S : WiringK (5 * 3) n m) (v : Fin (n + m * 5)) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  Fin.addCases (motive := fun _ => (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (fun i => LinearMap.proj i)
    (fun c => ∑ i : Fin 3, LinearMap.proj (S (finProdFinEquiv.symm c).1
      (bpos 3 (finProdFinEquiv.symm c).2 i))) v

/-- The substitution as an affine map. -/
noncomputable def xsub (S : WiringK (5 * 3) n m) :
    (Fin n → ZMod 2) →ᵃ[ZMod 2] (Fin (n + m * 5) → ZMod 2) :=
  (LinearMap.pi (xcoord S)).toAffineMap

theorem xsub_apply (S : WiringK (5 * 3) n m) (x : Fin n → ZMod 2) (v : Fin (n + m * 5)) :
    xsub S x v = xcoord S v x := rfl

theorem xsub_linear_apply (S : WiringK (5 * 3) n m) (x : Fin n → ZMod 2) (v : Fin (n + m * 5)) :
    (xsub S).linear x v = xcoord S v x := rfl

theorem xcoord_zv (S : WiringK (5 * 3) n m) (j : Fin m) (t : Fin 5) (x : Fin n → ZMod 2) :
    xcoord S (zv n j t) x = ∑ i : Fin 3, x (S j (bpos 3 t i)) := by
  simp only [xcoord, zv, Fin.addCases_right, Equiv.symm_apply_apply, LinearMap.sum_apply,
    LinearMap.proj_apply]

theorem bv_xor (a b : Bool) : bv (xor a b) = bv a + bv b := by
  cases a <;> cases b <;> decide

theorem bv_par : ∀ {r : ℕ} (f : Fin r → Bool), bv (par f) = ∑ i, bv (f i)
  | 0, _ => by simp [par]
  | _ + 1, f => by rw [par, bv_xor, bv_par, Fin.sum_univ_succ]

theorem ofZ_bv (b : Bool) : ofZ (bv b) = b := by cases b <;> decide

/-- On Boolean points the substitution is the honest witness. -/
theorem xsub_bv (S : WiringK (5 * 3) n m) (α : Fin n → Bool) :
    xsub S (fun i => bv (α i)) = fun v => bv (extend 3 (fun j p => S j p) α v) := by
  funext v
  rw [xsub_apply]
  refine Fin.addCases (fun i => ?_) (fun c => ?_) v
  · simp [xcoord, extend]
  · simp only [xcoord, extend, Fin.addCases_right, LinearMap.sum_apply, LinearMap.proj_apply,
      blk, bv_par]

theorem ofZ_xsub (S : WiringK (5 * 3) n m) (x : Fin n → ZMod 2) :
    (fun v => ofZ (xsub S x v)) = extend 3 (fun j p => S j p) (fun i => ofZ (x i)) := by
  have hx : x = fun i => bv (ofZ (x i)) := by funext i; rw [bv_ofZ]
  conv_lhs => rw [hx, xsub_bv]
  funext v; rw [ofZ_bv]

/-- Pull a parity clause on `x, z` back to the `x` variables. -/
noncomputable def pull (S : WiringK (5 * 3) n m) (D : FiniteParityClause (Fin (n + m * 5))) :
    FiniteParityClause (Fin n) :=
  MathResearch.restrictParityClause D (xsub S)

theorem pull_holds (S : WiringK (5 * 3) n m) (D : LinClause (n + m * 5)) (x : Fin n → ZMod 2) :
    MathResearch.clauseHolds (pull S (linCl D)) x ↔
      D.Sat (extend 3 (fun j p => S j p) (fun i => ofZ (x i))) := by
  rw [pull, MathResearch.restrict_clause_holds, linCl_holds, ofZ_xsub]

theorem pull_card_le {V U : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup U]
    [Module (ZMod 2) U] (D : MathResearch.ParityClause V) (f : U →ᵃ[ZMod 2] V) :
    (MathResearch.restrictParityClause D f).card ≤ D.card := by
  unfold MathResearch.restrictParityClause
  convert Finset.card_image_le

/-! ## The main clauses after substitution -/

/-- The pulled-back main clause of output `j` with forbidden block pattern `z`. -/
noncomputable def extA (S : WiringK (5 * 3) n m) (y : Fin m → Bool) (q : CanonIdx maj5 y) :
    FiniteParityClause (Fin n) :=
  pull S (linCl (toLin (univ.image fun t => (zv n q.1.1 t, !q.1.2 t))))

theorem extA_card (S : WiringK (5 * 3) n m) (y : Fin m → Bool) (q : CanonIdx maj5 y) :
    (extA S y q).card ≤ 5 := by
  unfold extA pull
  refine (pull_card_le _ _).trans ?_
  unfold linCl
  refine card_image_le.trans ?_
  unfold toLin
  refine card_image_le.trans (card_image_le.trans ?_)
  simp

/-- The variables of the polynomial of an affine map lie in its linear support. -/
theorem vars_fAP_subset (g : (Fin n → ZMod 2) →ᵃ[ZMod 2] ZMod 2) (V : Finset (Fin n))
    (hg : ∀ i, i ∉ V → g.linear (Pi.single i 1) = 0) :
    (MathResearch.finiteAffinePolynomial g).vars ⊆ V := by
  classical
  intro u hu
  simp only [MathResearch.finiteAffinePolynomial, LinearMap.coe_mk, AddHom.coe_mk] at hu
  have h1 := MvPolynomial.vars_add_subset _ _ hu
  rw [MvPolynomial.vars_C, Finset.empty_union] at h1
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (MvPolynomial.vars_sum_subset _ _ h1)
  obtain ⟨rfl, hc⟩ := mem_vars_smul_X hi
  by_contra huV
  apply hc
  convert hg u huV using 2
  funext j
  by_cases h : u = j
  · subst h; simp
  · simp [h, Ne.symm h]

set_option linter.constructorNameAsVariable false in
/-- **L1 for MAJ5∘XOR₃.** The clause polynomials of the pulled-back main clauses are frame-local
axioms of Lemma G's 15-ary frame. -/
theorem extA_hAx (S : WiringK (5 * 3) n m) (y : Fin m → Bool) :
    ∀ f ∈ Set.range (fun q => clauseFalsityPolynomial (extA S y q)), ∃ j,
      f.vars ⊆ (gFrame (majXor 3) S y).vars j ∧
      ∀ α, (gFrame (majXor 3) S y).con j α →
        MvPolynomial.eval (fun v => bval (ZMod 2) (α v)) f = 0 := by
  rintro _ ⟨⟨⟨j, z⟩, hz⟩, rfl⟩
  refine ⟨j, ?_, fun α hα => ?_⟩
  · simp only [clauseFalsityPolynomial]
    refine (MvPolynomial.vars_prod _).trans fun u hu => ?_
    rw [Finset.mem_biUnion] at hu
    obtain ⟨g, hg, hu⟩ := hu
    have hu' : u ∈ (MathResearch.finiteAffinePolynomial g).vars := by
      have := MvPolynomial.vars_sub_subset (p := (1 : MvPolynomial (Fin n) (ZMod 2)))
        (q := MathResearch.finiteAffinePolynomial g) hu
      rwa [MvPolynomial.vars_one, Finset.empty_union] at this
    simp only [extA, pull, MathResearch.restrictParityClause, linCl, toLin, mem_image] at hg
    obtain ⟨_, ⟨_, ⟨_, ⟨t, -, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hg
    refine vars_fAP_subset _ (univ.image (S j)) (fun i hi => ?_) hu'
    rw [AffineMap.comp_linear, LinearMap.comp_apply, litMap_linear]
    rw [Finset.sum_eq_single (zv n j t)]
    · dsimp only
      rw [Pi.single_eq_same, one_mul, xsub_linear_apply, xcoord_zv]
      refine Finset.sum_eq_zero fun i' _ => ?_
      rw [Pi.single_apply, ite_eq_right_iff]
      intro h; exact absurd (h ▸ mem_image_of_mem _ (mem_univ _)) hi
    · intro b _ hb; simp [hb]
    · simp
  · rw [clauseFalsityPolynomial_eval_eq_zero_iff, extA, pull_holds]
    simp only [ofZ_bval]
    rw [toLin_sat]
    have hcon : maj5 (blk 3 fun p => α (S j p)) = y j := hα
    have hne : (fun t => extend 3 (fun j p => S j p) α (zv n j t)) ≠ z := by
      intro e
      apply hz
      rw [← hcon, ← e]
      congr 1; funext t; dsimp only; rw [extend_z]
    obtain ⟨t, ht⟩ := Function.ne_iff.1 hne
    refine ⟨(zv n j t, !z t), mem_image.2 ⟨t, mem_univ _, rfl⟩, ?_⟩
    simp only at ht ⊢
    cases h : extend 3 (fun j p => S j p) α (zv n j t) <;> cases h' : z t <;> simp_all

/-! ## L3: the pulled-back refutation -/

/-- The initial clauses after substitution. -/
def extInit (S : WiringK (5 * 3) n m) (y : Fin m → Bool) : Set (FiniteParityClause (Fin n)) :=
  pull S '' dagInit (extCNF 3 S y)

/-- **L3.** A `ResLin` refutation of the extended CNF with `ℓ` lines gives an `AffineDAG` over
the `x` variables with `ℓ` lines from the pulled-back initial clauses, ending in `∅`. -/
theorem resLin_ext_pullback (S : WiringK (5 * 3) n m) (y : Fin m → Bool)
    {l : List (LinClause (n + m * 5))} (hl : ResLin (extCNF 3 S y) l)
    (hbot : (∅ : LinClause (n + m * 5)) ∈ l) :
    ∃ C : Fin l.length → FiniteParityClause (Fin n), Nonempty (AffineDAG (extInit S y) C) ∧
      ∃ finish, C finish = ∅ := by
  obtain ⟨C, hC, finish, hfin⟩ := resLin_index hl hbot
  refine ⟨fun i => pull S (C i), affineDAG_of_index _ _ fun i => ?_, finish, ?_⟩
  · rcases hC i with h | ⟨a, ha, b, hb, hab⟩
    · exact Or.inl ⟨C i, h, rfl⟩
    · exact Or.inr ⟨a, ha, b, hb, MathResearch.binary_semantic_restriction _ _ _ hab _⟩
  · simp only [pull, hfin, MathResearch.restrictParityClause, Finset.image_empty]

/-- Every pulled-back initial clause is covered by a main clause `extA`. -/
theorem extInit_cover (S : WiringK (5 * 3) n m) (y : Fin m → Bool) [Nonempty (CanonIdx maj5 y)] :
    ∀ D ∈ extInit S y, ∃ q, MathResearch.clauseEntails (extA S y q) D := by
  classical
  rintro _ ⟨D, hD, rfl⟩
  rcases hD with ⟨Cl, ⟨c, z, hz, rfl⟩, rfl⟩ | htaut
  · refine Fin.addCases (fun c' => ?_) (fun j => ?_) c hz
    · -- a check clause: a tautology after substitution
      intro hz'
      refine ⟨Classical.arbitrary _, fun x _ => ?_⟩
      rw [pull_holds]
      set w := extend 3 (fun j p => S j p) (fun i => ofZ (x i))
      have hs := extend_sat 3 (by norm_num) (fun j p => S j p) (fun i => ofZ (x i))
        (Fin.castAdd m c')
      have hy : extY (mxF 3 (fun j p => S j p) fun i => ofZ (x i)) (Fin.castAdd m c') =
          extY y (Fin.castAdd m c') := by simp [extY]
      rw [hy] at hs
      have hne : (fun q => w (extS 3 (fun j p => S j p) (Fin.castAdd m c') q)) ≠ z :=
        fun e => hz' (e ▸ hs)
      obtain ⟨q, hq⟩ := Function.ne_iff.1 hne
      rw [toLin_sat]
      refine ⟨(extS 3 (fun j p => S j p) (Fin.castAdd m c') q, !z q),
        mem_image.2 ⟨q, mem_univ _, rfl⟩, ?_⟩
      simp only at hq ⊢
      cases h : w (extS 3 (fun j p => S j p) (Fin.castAdd m c') q) <;> cases h' : z q <;>
        simp_all
    · -- a main clause: exactly `extA`
      intro hz'
      have hP : extP 3 m (Fin.natAdd (m * 5) j) = maj5 := by simp [extP]
      have hY : extY y (Fin.natAdd (m * 5) j) = y j := by simp [extY]
      have hS : extS 3 (fun j p => S j p) (Fin.natAdd (m * 5) j) = zv n j := by simp [extS]
      rw [hP, hY] at hz'
      refine ⟨⟨(j, z), hz'⟩, fun x hx => ?_⟩
      simp only [extA] at hx
      rw [hS]
      exact hx
  · exact ⟨Classical.arbitrary _, fun x _ => by
      rw [pull, MathResearch.restrict_clause_holds]; exact htaut _⟩

end MajXor
