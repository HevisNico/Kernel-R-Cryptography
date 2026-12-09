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

/-- The numerical end of the argument: if `C(n,k) ≤ 2|Good|` and
`|Good| ≤ Lc·C(n − (h(k+1)+1) + k, k)`, then `exp((h−1)k²/n) ≤ 2 Lc`. -/
theorem exp_bound_of_good {n k h G Lc : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k) (hhk : h * (k + 1) + 1 ≤ n)
    (hGood : (n.choose k : ℝ) ≤ 2 * G)
    (hbraun : G ≤ Lc * (n - (h * (k + 1) + 1) + k).choose k) :
    Real.exp (((h - 1 : ℕ) : ℝ) * k ^ 2 / n) ≤ 2 * Lc := by
  have hn : 0 < n := by omega
  set A := n.choose k
  have hkn : k ≤ n := by nlinarith
  have hA : 0 < A := Nat.choose_pos hkn
  obtain ⟨N', hN'⟩ : ∃ N', N' = n - (h * (k + 1) + 1) + k := ⟨_, rfl⟩
  rw [← hN'] at hbraun
  have hhk1 : k + 1 ≤ h * (k + 1) := Nat.le_mul_of_pos_left _ hh
  have hN'n : N' ≤ n := by omega
  have hN'k : k ≤ N' := by omega
  have hcomp := choose_mul_pow_le_of_le hN'n k
  have hpow : (n : ℝ) ^ k ≤ 2 * Lc * (N' : ℝ) ^ k := by
    have hb : (G : ℝ) ≤ Lc * N'.choose k := by exact_mod_cast hbraun
    have hnk : (0 : ℝ) ≤ (n : ℝ) ^ k := by positivity
    have hL0 : (0 : ℝ) ≤ Lc := by positivity
    have h0 : (A : ℝ) ≤ 2 * Lc * N'.choose k := by linarith
    have h2 : ((N'.choose k * n ^ k : ℕ) : ℝ) ≤ ((A * N' ^ k : ℕ) : ℝ) := by exact_mod_cast hcomp
    push_cast at h2
    have hA' : (0 : ℝ) < A := by exact_mod_cast hA
    have : (A : ℝ) * n ^ k ≤ A * (2 * Lc * (N' : ℝ) ^ k) :=
      calc (A : ℝ) * n ^ k ≤ 2 * Lc * N'.choose k * n ^ k := mul_le_mul_of_nonneg_right h0 hnk
        _ = 2 * Lc * (N'.choose k * n ^ k) := by ring
        _ ≤ 2 * Lc * (A * N' ^ k) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = A * (2 * Lc * (N' : ℝ) ^ k) := by ring
    exact le_of_mul_le_mul_left this hA'
  -- `exp(k (n − N')/n) ≤ (n/N')^k`
  have hN'pos : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hgap : ((h - 1 : ℕ) : ℝ) * k ≤ (n : ℝ) - N' := by
    have : (h - 1) * k + N' ≤ n := by
      have : (h - 1) * k + k ≤ h * (k + 1) + 1 := by
        rcases Nat.exists_eq_add_of_le hh with ⟨h', rfl⟩
        simp only [Nat.add_sub_cancel_left]; nlinarith
      omega
    have : (((h - 1) * k + N' : ℕ) : ℝ) ≤ n := by exact_mod_cast this
    push_cast at this; linarith
  have hratio : Real.exp (((h - 1 : ℕ) : ℝ) * k / n) ≤ n / N' := by
    rw [le_div_iff₀ hN'pos]
    have h1 := Real.add_one_le_exp (-(((h - 1 : ℕ) : ℝ) * k / n))
    have h2 : Real.exp (((h - 1 : ℕ) : ℝ) * k / n) * Real.exp (-(((h - 1 : ℕ) : ℝ) * k / n)) = 1 := by
      rw [← Real.exp_add]; simp
    have h3 : (N' : ℝ) ≤ n * (-(((h - 1 : ℕ) : ℝ) * k / n) + 1) := by
      rw [mul_add, mul_one, mul_neg, mul_div_cancel₀ _ hnpos.ne']; linarith
    have hE : 0 < Real.exp (((h - 1 : ℕ) : ℝ) * k / n) := Real.exp_pos _
    calc Real.exp (((h - 1 : ℕ) : ℝ) * k / n) * N'
        ≤ Real.exp (((h - 1 : ℕ) : ℝ) * k / n) * (n * Real.exp (-(((h - 1 : ℕ) : ℝ) * k / n))) := by
          gcongr; exact h3.trans (by gcongr)
      _ = n := by rw [mul_left_comm, h2, mul_one]
  have hfin : Real.exp (((h - 1 : ℕ) : ℝ) * k ^ 2 / n) ≤ 2 * Lc := by
    have e : Real.exp (((h - 1 : ℕ) : ℝ) * k ^ 2 / n) = Real.exp (((h - 1 : ℕ) : ℝ) * k / n) ^ k := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [e]
    calc Real.exp (((h - 1 : ℕ) : ℝ) * k / n) ^ k ≤ ((n : ℝ) / N') ^ k := by
          gcongr
      _ = (n : ℝ) ^ k / (N' : ℝ) ^ k := div_pow _ _ _
      _ ≤ 2 * Lc := by rw [div_le_iff₀ (by positivity)]; exact hpow
  exact hfin

/-- **Unconditional Res(⊕) lower bound for the MAJ5∘XOR₃ learner on an expanding
bounded-degree 15-wiring.** With `|N(T)| ≥ 55|T|/4` for `|T| ≤ s`, variable degree `≤ d₀`,
`m ≥ 1`, `h, k ≥ 1`, `1092 d₀ k (max(2h+5, 4h+1)+1) ≤ s`, `16380 d₀ ≤ s`, `h(k+1)+1 ≤ n`, and,
with `ρ = 4^15 (15 d₀)²`, `z = ρ² k / n ≤ 1/4`, `64 m z² ≤ 1`: every Res(⊕) refutation of the
learner's extended CNF (for every `y`) has `exp((h−1)k²/n) ≤ 2(3·size + 32m)`. -/
theorem resLin_ext_braun_expanding (S : WiringK (5 * 3) n m) (hm : 0 < m) {s d₀ : ℕ}
    (hexp : ∀ T : Finset (Fin m), T.card ≤ s → (55 / 4 : ℝ) * T.card ≤ (nbhdK S T).card)
    (hd₀ : 1 ≤ d₀)
    (hdeg : ∀ v, (univ.filter fun q : Fin m × Fin (5 * 3) => S q.1 q.2 = v).card ≤ d₀)
    (h k : ℕ) (hh : 1 ≤ h) (hk : 1 ≤ k)
    (hB : 1092 * d₀ * (k * (max (2 * h + 5) (4 * h + 1) + 1)) ≤ s) (hs : 16380 * d₀ ≤ s)
    (hhk : h * (k + 1) + 1 ≤ n)
    (hz : ((4 ^ 15 * (15 * d₀) ^ 2 : ℕ) : ℝ) ^ 2 * ((k : ℝ) / n) ≤ 1 / 4)
    (hz2 : 64 * m * ((((4 ^ 15 * (15 * d₀) ^ 2 : ℕ) : ℝ) ^ 2 * ((k : ℝ) / n)) ^ 2) ≤ 1)
    (y : Fin m → Bool) {l : List (LinClause (n + m * 5))} (hl : ResLin (extCNF 3 S y) l)
    (hbot : (∅ : LinClause (n + m * 5)) ∈ l) :
    Real.exp (((h - 1 : ℕ) : ℝ) * k ^ 2 / n) ≤ 2 * (3 * l.length + 32 * m) := by
  classical
  have hP2 : Stifled2 (5 * 3) (majXor 3) := stifled2_majXor (by norm_num)
  have hn : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (CanonIdx maj5 y) := by
    obtain ⟨z, hz⟩ := forcing3_maj5 {0, 1, 2} (by decide) (!y ⟨0, hm⟩)
    exact ⟨⟨(⟨0, hm⟩, z), by rw [hz z fun _ _ => rfl]; cases y ⟨0, hm⟩ <;> decide⟩⟩
  have hexp' : ∀ T : Finset (Fin m), T.card ≤ s →
      (((5 * 3 : ℕ) : ℝ) - 1 - 1 / 4) * T.card ≤ (nbhdK S T).card := by
    intro T hT; have := hexp T hT; norm_num at this ⊢; linarith
  set G := gFrame (majXor 3) S y
  have hnb : ∀ X : Finset (Fin n), d₀ * X.card * 1092 ≤ s →
      2 * ((G.nb X).card : ℝ) ≤ (1 - 2 * (1 / 4)) / 3 * s := by
    intro X hX
    have h1 := nb_card_le (majXor 3) S y X
    have h2 := slots_card_le S hdeg X
    have hC : (5 * 3 - 1).choose 2 = 91 := by decide
    rw [hC] at h1
    have : 2 * (G.nb X).card * 6 ≤ s := by nlinarith
    have : (2 * (G.nb X).card * 6 : ℝ) ≤ s := by exact_mod_cast this
    linarith
  have hD : ∀ X : Finset (Fin n), X.card ≤ k * (max (2 * h + 5) (4 * h + 1) + 1) →
      2 * ((G.nb X).card : ℝ) ≤ (1 - 2 * (1 / 4)) / 3 * s := fun X hX =>
    hnb X (le_trans (le_of_le_of_eq (Nat.mul_le_mul_right 1092 (Nat.mul_le_mul_left d₀ hX))
      (by ring)) hB)
  have hvars : ∀ j, 2 * ((G.nb (G.vars j)).card : ℝ) ≤ (1 - 2 * (1 / 4)) / 3 * s := by
    intro j
    refine hnb _ ?_
    have : (G.vars j).card ≤ 15 :=
      card_image_le.trans (le_of_eq (by rw [card_univ, Fintype.card_fin]))
    calc d₀ * (G.vars j).card * 1092 ≤ d₀ * 15 * 1092 := by gcongr
      _ ≤ s := by omega
  set Good := (powersetCard k (univ : Finset (Fin n))).filter fun t => G.Sup s t = ∅
  have hGk : ∀ t ∈ Good, t.card ≤ k := fun t ht => (mem_powersetCard.1 (mem_filter.1 ht).1).2.le
  have hGs : ∀ t ∈ Good, G.Sup s t = ∅ := fun t ht => (mem_filter.1 ht).2
  obtain ⟨C, ⟨dag⟩, finish, hfin⟩ := resLin_ext_pullback S y hl hbot
  have hbraun := braun_mn_bound G (δ := (1 - 2 * (1 / 4)) / 3) (by norm_num) (by omega)
    (fun T hT => bd_card_ge (majXor 3) S y (by norm_num) hP2 T (hexp' T hT)) h k 5 hh hk hD
    hvars _ (extA_hAx S y) (extInit S y) C dag finish hfin (extA S y) (extA_card S y)
    (extInit_cover S y) (fun q => ⟨q, rfl⟩) Good hGk hGs
  simp only [Fintype.card_fin] at hbraun
  have hbad := card_bad_le (ar := 5 * 3) (majXor 3) S y (by norm_num) hP2 hexp'
    (card_nbrs_le S hdeg) (Dg := 5 * 3 * d₀) (by omega) hn k (by
      have e : (5 * 3 * d₀) = 15 * d₀ := by ring
      rw [e]; exact hz)
  have hsplit := card_filter_add_card_filter_not (s := powersetCard k (univ : Finset (Fin n)))
    (fun t => G.Sup s t = ∅)
  rw [card_powersetCard, card_univ, Fintype.card_fin] at hsplit
  have hGood : (n.choose k : ℝ) ≤ 2 * Good.card := by
    have h1 : ((Good.card : ℕ) : ℝ) + (((powersetCard k (univ : Finset (Fin n))).filter
        fun t => ¬ G.Sup s t = ∅).card : ℝ) = n.choose k := by exact_mod_cast hsplit
    have e : (5 * 3 * d₀) = 15 * d₀ := by ring
    rw [e] at hbad
    have h2 : (32 * m * ((((4 ^ 15 * (15 * d₀) ^ 2 : ℕ) : ℝ) ^ 2 * ((k : ℝ) / n)) ^ 2)) *
        n.choose k ≤ n.choose k / 2 := by
      have hA0 : (0 : ℝ) ≤ n.choose k := by positivity
      nlinarith
    have := hbad.trans h2
    linarith
  clear hbad hz hz2
  have hfin := exp_bound_of_good hh hk hhk hGood hbraun
  have hJ : Fintype.card (CanonIdx maj5 y) ≤ 32 * m := card_canonIdx_le maj5 y
  have : ((3 * l.length + Fintype.card (CanonIdx maj5 y) : ℕ) : ℝ) ≤ 3 * l.length + 32 * m := by
    have : 3 * l.length + Fintype.card (CanonIdx maj5 y) ≤ 3 * l.length + 32 * m := by omega
    exact_mod_cast this
  linarith

open Classical in
/-- **Unconditional Res(⊕) lower bound for the MAJ5∘XOR₃ learner on uniformly random
15-wirings.** With `m ≤ Δn` (`Δ ≥ 1`, `m ≥ 1`), `n ≥ 350`, `224K⁴s ≤ n` (`K = 14e¹⁵Δ`),
`d₀ + 1 ≥ 60eΔ`, and `h, k` as in `resLin_ext_braun_expanding`: all but a
`448K⁴/n + e·n·2^{−(d₀+1)}` fraction of the `(n)₁₅^m` wirings have, for every `y`, every
Res(⊕) refutation of the extended CNF of size with `exp((h−1)k²/n) ≤ 2(3·size + 32m)`. -/
theorem resLin_ext_braun_random {Δ : ℝ} (hΔ : 1 ≤ Δ) (hm : (m : ℝ) ≤ Δ * n) (hm1 : 0 < m)
    (hn : 350 ≤ n) {s d₀ : ℕ} (hsn : 224 * K15 Δ ^ 4 * s ≤ n) (hd₀ : 60 * Real.exp 1 * Δ ≤ d₀ + 1)
    (h k : ℕ) (hh : 1 ≤ h) (hk : 1 ≤ k)
    (hB : 1092 * d₀ * (k * (max (2 * h + 5) (4 * h + 1) + 1)) ≤ s) (hs : 16380 * d₀ ≤ s)
    (hhk : h * (k + 1) + 1 ≤ n)
    (hz : ((4 ^ 15 * (15 * d₀) ^ 2 : ℕ) : ℝ) ^ 2 * ((k : ℝ) / n) ≤ 1 / 4)
    (hz2 : 64 * m * ((((4 ^ 15 * (15 * d₀) ^ 2 : ℕ) : ℝ) ^ 2 * ((k : ℝ) / n)) ^ 2) ≤ 1) :
    ((univ.filter fun S : W15 n m => ¬ ∀ (y : Fin m → Bool) (l : List (LinClause (n + m * 5))),
        ResLin (extCNF 3 S y) l → (∅ : LinClause (n + m * 5)) ∈ l →
          Real.exp (((h - 1 : ℕ) : ℝ) * k ^ 2 / n) ≤ 2 * (3 * l.length + 32 * m)).card : ℝ) ≤
      (448 * K15 Δ ^ 4 / n + n * Real.exp 1 * (1 / 2) ^ (d₀ + 1)) * Fintype.card (W15 n m) := by
  have hd₁ : 1 ≤ d₀ := by
    have h2 : (2 : ℝ) < d₀ + 1 := by
      have := Real.add_one_le_exp (1 : ℝ); nlinarith
    have : (1 : ℝ) < d₀ := by linarith
    exact_mod_cast this.le
  have hsub : (univ.filter fun S : W15 n m => ¬ ∀ (y : Fin m → Bool)
        (l : List (LinClause (n + m * 5))), ResLin (extCNF 3 S y) l →
          (∅ : LinClause (n + m * 5)) ∈ l →
          Real.exp (((h - 1 : ℕ) : ℝ) * k ^ 2 / n) ≤ 2 * (3 * l.length + 32 * m)) ⊆
      (univ.filter fun S : W15 n m => ¬ Expands15 S s) ∪
        (univ.filter fun S : W15 n m => ¬ HeavyOK15 S 1 d₀) := by
    intro S hS
    simp only [mem_filter, mem_univ, true_and, mem_union] at hS ⊢
    by_contra hc
    push Not at hc
    apply hS
    intro y l hl hbot
    have hdeg : ∀ v, (univ.filter fun q : Fin m × Fin 15 => S q.1 q.2 = v).card ≤ d₀ := by
      intro v
      have := hc.2 {v} (by simp)
      have e : slots (k := 15) S {v} = univ.filter fun q : Fin m × Fin 15 => S q.1 q.2 = v := by
        ext q; simp [slots]
      rwa [e] at this
    have hexp : ∀ T : Finset (Fin m), T.card ≤ s → (55 / 4 : ℝ) * T.card ≤ (nbhdK S T).card := by
      intro T hT; have := expands15_hexp hc.1 T hT; norm_num at this ⊢; linarith
    exact resLin_ext_braun_expanding S hm1 hexp hd₁ hdeg h k hh hk hB hs hhk hz hz2 y hl hbot
  refine (Nat.cast_le.2 ((card_le_card hsub).trans (card_union_le _ _))).trans ?_
  push_cast
  have hE := card_not_expands15_le hΔ hm (by omega) hsn
  have hH := card_not_heavy15_le (m := m) hn (a := 1) (L := d₀) (by omega)
  have hT := heavy_term15 hΔ hm (by omega) (a := 1) (ℓ := d₀ + 1) (Λ := d₀ + 1) le_rfl (by omega)
    (by exact_mod_cast hd₀)
  simp only [Nat.cast_one, div_one, pow_one] at hT
  have hW : (0 : ℝ) ≤ Fintype.card (W15 n m) := by positivity
  have hH' : ((univ.filter fun S : W15 n m => ¬ HeavyOK15 S 1 d₀).card : ℝ) ≤
      n * Real.exp 1 * (1 / 2) ^ (d₀ + 1) * Fintype.card (W15 n m) := by
    refine hH.trans ?_
    simp only [Nat.cast_one] at hT ⊢
    exact mul_le_mul_of_nonneg_right hT hW
  calc _ ≤ 448 * K15 Δ ^ 4 / n * Fintype.card (W15 n m) +
        n * Real.exp 1 * (1 / 2) ^ (d₀ + 1) * Fintype.card (W15 n m) := add_le_add hE hH'
    _ = _ := by ring

end MajXor
