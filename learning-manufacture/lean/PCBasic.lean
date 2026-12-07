import Mathlib

/-! # Polynomial Calculus with Boolean axioms, soundness, and Razborov's R-operator criterion

* Lines are polynomials `p : MvPolynomial σ F` over a field `F`.
* `PCDerivable Ax D p`: `p` is derivable in degree `≤ D` from the axioms `Ax` and the Boolean
  axioms `x² − x`, by linear combinations and multiplication by a variable (all lines of total
  degree `≤ D`). A degree-`D` refutation is a derivation of `1` (`PCRefutes`).
* `pc_sound`: if a Boolean point zeroes every axiom, there is no refutation (in any degree).
* `clausePoly C`: the standard encoding of a clause (it vanishes exactly where `C` is satisfied).
* Multilinear polynomials `Pol σ F = Finset σ → F` (coefficient of each multilinear monomial),
  multilinearisation `ML`, multiplication by a variable `mulVar`, evaluation `ev` at Boolean points.
* **`no_refutation_of_R`** (Razborov's criterion, MN Lemma 3.15): a linear operator `R` on
  multilinear polynomials with `R 1 ≠ 0`, `R (ML f) = 0` for the axioms, and
  `R (x·t) = R (x·R t)` for every monomial `t` of degree `< D`, rules out degree-`D` refutations.
-/

set_option linter.unusedSectionVars false

namespace PCLower

open Finset MvPolynomial

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {F : Type*} [Field F]

/-! ## Polynomial Calculus -/

/-- Boolean values in the field. -/
def bval (F : Type*) [Field F] (b : Bool) : F := if b then 1 else 0

/-- Derivability in Polynomial Calculus of degree `≤ D` from `Ax` and the Boolean axioms. -/
inductive PCDerivable (Ax : Set (MvPolynomial σ F)) (D : ℕ) : MvPolynomial σ F → Prop
  | ax {p : MvPolynomial σ F} : p ∈ Ax → p.totalDegree ≤ D → PCDerivable Ax D p
  | bool (i : σ) : 2 ≤ D → PCDerivable Ax D (X i ^ 2 - X i)
  | lin {p q : MvPolynomial σ F} (a b : F) : PCDerivable Ax D p → PCDerivable Ax D q →
      PCDerivable Ax D (a • p + b • q)
  | mul {p : MvPolynomial σ F} (i : σ) : PCDerivable Ax D p → (X i * p).totalDegree ≤ D →
      PCDerivable Ax D (X i * p)

/-- A degree-`D` PC refutation of `Ax` exists. -/
def PCRefutes (Ax : Set (MvPolynomial σ F)) (D : ℕ) : Prop := PCDerivable Ax D 1

theorem PCDerivable.eval_eq_zero {Ax : Set (MvPolynomial σ F)} {D : ℕ} (α : σ → Bool)
    (hα : ∀ f ∈ Ax, eval (fun v => bval F (α v)) f = 0) {p : MvPolynomial σ F}
    (h : PCDerivable Ax D p) : eval (fun v => bval F (α v)) p = 0 := by
  induction h with
  | ax hp _ => exact hα _ hp
  | bool i _ => cases α i <;> simp [bval]
  | lin a b _ _ ih1 ih2 => simp [ih1, ih2]
  | mul i _ _ ih => simp [ih]

/-- **Soundness.** If some Boolean point zeroes every axiom, no PC refutation exists. -/
theorem pc_sound {Ax : Set (MvPolynomial σ F)} {D : ℕ} (α : σ → Bool)
    (hα : ∀ f ∈ Ax, eval (fun v => bval F (α v)) f = 0) : ¬ PCRefutes Ax D := fun h => by
  have := PCDerivable.eval_eq_zero α hα h
  simp at this

/-- The polynomial of a clause: the product of `1 − x` over positive and `x` over negative
literals; it is `0` exactly at the points satisfying the clause. -/
noncomputable def clausePoly (F : Type*) [Field F] (C : Finset (σ × Bool)) : MvPolynomial σ F :=
  ∏ l ∈ C, if l.2 then 1 - X l.1 else X l.1

theorem eval_clausePoly (C : Finset (σ × Bool)) (α : σ → Bool) :
    eval (fun v => bval F (α v)) (clausePoly F C) = 0 ↔ ∃ l ∈ C, α l.1 = l.2 := by
  simp only [clausePoly, map_prod, prod_eq_zero_iff]
  refine exists_congr fun l => and_congr_right fun _ => ?_
  rcases l with ⟨v, b⟩
  cases b <;> cases h : α v <;> simp [bval, h]

theorem vars_clausePoly (C : Finset (σ × Bool)) :
    (clausePoly F C).vars ⊆ C.image Prod.fst := by
  refine (vars_prod _).trans ?_
  intro v hv
  obtain ⟨l, hl, hv⟩ := mem_biUnion.1 hv
  refine mem_image.2 ⟨l, hl, ?_⟩
  split_ifs at hv
  · have := vars_sub_subset (R := F) (p := 1) (q := X l.1) hv
    simp only [vars_one, vars_X, empty_union, mem_singleton] at this
    exact this.symm
  · simp only [vars_X, mem_singleton] at hv; exact hv.symm

/-! ## Multilinear polynomials -/

/-- Multilinear polynomials: the coefficient of each multilinear monomial `∏_{v∈t} x_v`. -/
abbrev Pol (σ F : Type*) := Finset σ → F

/-- The monomial `∏_{v∈t} x_v`. -/
def mono (F : Type*) [Field F] (t : Finset σ) : Pol σ F := Pi.single t 1

/-- Evaluation at a Boolean point. -/
def ev (f : Pol σ F) (α : σ → Bool) : F := ∑ t, if ∀ v ∈ t, α v = true then f t else 0

theorem ev_add (f g : Pol σ F) (α : σ → Bool) : ev (f + g) α = ev f α + ev g α := by
  simp only [ev, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  split_ifs <;> simp

theorem ev_smul (c : F) (f : Pol σ F) (α : σ → Bool) : ev (c • f) α = c * ev f α := by
  simp only [ev, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  split_ifs <;> simp

theorem ev_sub (f g : Pol σ F) (α : σ → Bool) : ev (f - g) α = ev f α - ev g α := by
  have := ev_add (f - g) g α
  simp only [sub_add_cancel] at this
  rw [this]; ring

theorem ev_zero (α : σ → Bool) : ev (0 : Pol σ F) α = 0 := by simp [ev]

theorem ev_mono_empty (α : σ → Bool) : ev (mono F (∅ : Finset σ)) α = 1 := by
  simp only [ev, mono]
  rw [sum_eq_single (∅ : Finset σ)]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- Evaluation as a sum over the subsets of the true variables. -/
theorem ev_eq_powerset (f : Pol σ F) (α : σ → Bool) :
    ev f α = ∑ t ∈ (univ.filter fun v => α v = true).powerset, f t := by
  rw [ev, ← sum_filter]
  congr 1
  ext t; simp [subset_iff]

/-- Multiplication of a multilinear polynomial by the variable `x` (multilinearised). -/
def mulVar (x : σ) (f : Pol σ F) : Pol σ F := fun t => if x ∈ t then f t + f (t.erase x) else 0

/-- `mulVar` as a linear map. -/
def mulVarL (x : σ) : Pol σ F →ₗ[F] Pol σ F where
  toFun := mulVar x
  map_add' f g := by
    ext t; simp only [mulVar, Pi.add_apply]; split_ifs <;> ring
  map_smul' c f := by
    ext t; simp only [mulVar, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

theorem mulVarL_apply (x : σ) (f : Pol σ F) : mulVarL x f = mulVar x f := rfl

theorem mulVar_mono (x : σ) (t : Finset σ) : mulVar x (mono F t) = mono F (insert x t) := by
  ext u
  simp only [mulVar, mono, Pi.single_apply]
  by_cases hx : x ∈ u
  · simp only [hx, ite_true]
    by_cases hxt : x ∈ t
    · rw [insert_eq_of_mem hxt]
      have : u.erase x ≠ t := fun h => by rw [← h] at hxt; simp at hxt
      simp [this]
    · by_cases hu : u = insert x t
      · subst hu; simp [hxt, erase_insert hxt]
      · have h1 : u ≠ t := fun h => hxt (h ▸ hx)
        have h2 : u.erase x ≠ t := fun h => hu (by rw [← h, insert_erase hx])
        simp [h1, h2, hu]
  · have : u ≠ insert x t := fun h => hx (h ▸ mem_insert_self x t)
    simp [hx, this]

theorem ev_mulVar (x : σ) (f : Pol σ F) (α : σ → Bool) :
    ev (mulVar x f) α = bval F (α x) * ev f α := by
  rw [ev_eq_powerset, ev_eq_powerset]
  set A := univ.filter fun v => α v = true
  by_cases hx : α x = true
  · have hxA : x ∈ A := by simp [A, hx]
    rw [← insert_erase hxA, sum_powerset_insert (notMem_erase x A),
      sum_powerset_insert (notMem_erase x A)]
    have h1 : ∑ t ∈ (A.erase x).powerset, mulVar x f t = 0 := by
      refine sum_eq_zero fun t ht => ?_
      have : x ∉ t := fun h => notMem_erase x A (mem_powerset.1 ht h)
      simp [mulVar, this]
    have h2 : ∑ t ∈ (A.erase x).powerset, mulVar x f (insert x t) =
        ∑ t ∈ (A.erase x).powerset, (f (insert x t) + f t) := by
      refine sum_congr rfl fun t ht => ?_
      have : x ∉ t := fun h => notMem_erase x A (mem_powerset.1 ht h)
      simp [mulVar, erase_insert this]
    rw [h1, h2, sum_add_distrib]
    simp [bval, hx]; ring
  · have h0 : ∀ t ∈ A.powerset, mulVar x f t = 0 := by
      intro t ht
      have : x ∉ t := fun h => by
        have := mem_powerset.1 ht h; simp [A] at this; exact hx this
      simp [mulVar, this]
    rw [sum_eq_zero h0]
    simp [bval, hx]

/-! ## Multilinearisation -/

/-- Multilinearisation: `x^a ↦ x` (on every exponent `a ≥ 1`). -/
noncomputable def MLf (p : MvPolynomial σ F) : Pol σ F :=
  fun t => ∑ s ∈ p.support, if s.support = t then p.coeff s else 0

theorem MLf_eq_sum {p : MvPolynomial σ F} {A : Finset (σ →₀ ℕ)} (hA : p.support ⊆ A)
    (t : Finset σ) : MLf p t = ∑ s ∈ A, if s.support = t then p.coeff s else 0 := by
  refine sum_subset hA fun s _ hs => ?_
  rw [notMem_support_iff.1 hs]; simp

/-- Multilinearisation as a linear map. -/
noncomputable def ML : MvPolynomial σ F →ₗ[F] Pol σ F where
  toFun := MLf
  map_add' p q := by
    ext t
    have hs : (p + q).support ⊆ p.support ∪ q.support := support_add
    simp only [Pi.add_apply]
    rw [MLf_eq_sum hs, MLf_eq_sum subset_union_left, MLf_eq_sum subset_union_right,
      ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    split_ifs <;> simp
  map_smul' c p := by
    ext t
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [MLf_eq_sum (support_smul (a := c) (f := p)), MLf, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    split_ifs <;> simp

theorem ML_apply (p : MvPolynomial σ F) (t : Finset σ) :
    ML p t = ∑ s ∈ p.support, if s.support = t then p.coeff s else 0 := rfl

theorem ML_monomial (s : σ →₀ ℕ) (a : F) : ML (monomial s a) = a • mono F s.support := by
  ext t
  rw [ML_apply]
  classical
  by_cases ha : a = 0
  · subst ha; simp
  rw [support_monomial]
  simp only [ha, ite_false, sum_singleton]
  simp [mono, Pi.single_apply, coeff_monomial, eq_comm]

theorem ML_one : ML (1 : MvPolynomial σ F) = mono F ∅ := by
  rw [← C_1, ← monomial_zero', ML_monomial]; simp

theorem ML_X_mul (i : σ) (p : MvPolynomial σ F) : ML (X i * p) = mulVar i (ML p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [X, monomial_mul_monomial, one_mul, ML_monomial, ML_monomial]
    have : (Finsupp.single i 1 + s).support = insert i s.support := by
      ext v
      simp only [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply, mem_insert]
      by_cases h : v = i
      · subst h; simp
      · simp [h]
    rw [this, ← mulVar_mono]
    ext t; simp only [mulVar, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
  | add p q hp hq =>
    rw [mul_add, map_add, hp, hq, map_add, ← mulVarL_apply, ← mulVarL_apply, ← mulVarL_apply,
      map_add]

theorem ML_bool (i : σ) : ML (X i ^ 2 - X i : MvPolynomial σ F) = 0 := by
  have h1 : ML (X i : MvPolynomial σ F) = mono F {i} := by
    have := ML_X_mul (F := F) i 1
    rw [mul_one, ML_one, mulVar_mono] at this
    simpa using this
  rw [map_sub, sq, ML_X_mul, h1, mulVar_mono]
  simp

theorem ev_ML (p : MvPolynomial σ F) (α : σ → Bool) :
    ev (ML p) α = eval (fun v => bval F (α v)) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [ML_monomial, ev_smul, eval_monomial]
    congr 1
    simp only [ev, mono, Pi.single_apply]
    rw [sum_eq_single s.support (fun b _ hb => by simp [hb]) (by simp)]
    simp only [ite_true]
    rw [Finsupp.prod]
    by_cases h : ∀ v ∈ s.support, α v = true
    · rw [ite_eq_left h]
      symm
      refine prod_eq_one fun v hv => ?_
      simp [bval, h v hv]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨v, hv, hf⟩ := h
      symm
      refine prod_eq_zero hv ?_
      have : s v ≠ 0 := Finsupp.mem_support_iff.1 hv
      simp [bval, hf, this]
  | add p q hp hq => rw [map_add, ev_add, hp, hq, map_add]

theorem ML_support_card {p : MvPolynomial σ F} {t : Finset σ} (h : ML p t ≠ 0) :
    t.card ≤ p.totalDegree := by
  rw [ML_apply] at h
  obtain ⟨s, hs, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  have hst : s.support = t := by by_contra h'; simp [h'] at hne
  subst hst
  refine le_trans ?_ (le_totalDegree hs)
  rw [Finsupp.sum]
  calc s.support.card = ∑ v ∈ s.support, 1 := by simp
    _ ≤ _ := sum_le_sum fun v hv => Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hv)

theorem ML_support_vars {p : MvPolynomial σ F} {t : Finset σ} (h : ML p t ≠ 0) :
    t ⊆ p.vars := by
  rw [ML_apply] at h
  obtain ⟨s, hs, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  have hst : s.support = t := by by_contra h'; simp [h'] at hne
  subst hst
  intro v hv
  exact (mem_vars_iff_mem_support v).2 ⟨s, hs, hv⟩

/-! ## Razborov's criterion -/

/-- Decomposition of a multilinear polynomial into monomials. -/
theorem pol_eq_sum (g : Pol σ F) : g = ∑ t, g t • mono F t := by
  conv_lhs => rw [← univ_sum_single g]
  refine sum_congr rfl fun t _ => ?_
  ext u; simp [mono, Pi.single_apply]

/-- **Razborov's criterion (MN Lemma 3.15).** -/
theorem no_refutation_of_R {Ax : Set (MvPolynomial σ F)} {D : ℕ} (R : Pol σ F →ₗ[F] Pol σ F)
    (h1 : R (mono F ∅) ≠ 0)
    (h2 : ∀ f ∈ Ax, f.totalDegree ≤ D → R (ML f) = 0)
    (h3 : ∀ t : Finset σ, t.card < D → ∀ x : σ,
      R (mulVar x (mono F t)) = R (mulVar x (R (mono F t)))) :
    ¬ PCRefutes Ax D := by
  -- invariant: every derivable line is killed by `R ∘ ML`
  have key : ∀ p, PCDerivable Ax D p → R (ML p) = 0 := by
    intro p h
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
  intro h
  have := key 1 h
  rw [ML_one] at this
  exact h1 this

end PCLower
