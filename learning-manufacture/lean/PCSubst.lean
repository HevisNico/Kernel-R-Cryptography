import LemmaG

/-! # PC toolkit: completeness for Boolean-vanishing polynomials, local completeness, substitution

Over any field `F`:

* `pc_mul_poly`: a derivable `q` can be multiplied by any `g` with `deg g + deg q ≤ D`.
* `pol_unique`: a multilinear polynomial vanishing on `{0,1}^σ` is `0`.
* **`bool_complete`**: every polynomial of degree `≤ D` (`D ≥ 2`) vanishing on `{0,1}^σ` is
  derivable in degree `D` from the Boolean axioms alone.
* **`local_complete`**: a polynomial of degree `≤ D` (`D ≥ k`) whose Boolean values depend only on
  `x_{S j}` and that vanishes wherever constraint `j` holds is derivable in degree `D` from the
  canonical clauses of `j`.
* **`pc_subst`**: substituting each variable `v` by a polynomial `ψ v` of degree `≤ e` maps a
  degree-`D` refutation of `Ax'` to a degree-`D'` refutation of `Ax` whenever `eD ≤ D'` and the
  substituted axioms and Boolean axioms are derivable in degree `D'`.
-/

set_option linter.unusedSectionVars false

namespace PCLower

open Finset MvPolynomial HardHalf

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {F : Type*} [Field F]
  {Ax : Set (MvPolynomial σ F)} {D : ℕ}

/-! ## Closure properties -/

theorem pc_zero {q : MvPolynomial σ F} (h : PCDerivable Ax D q) : PCDerivable Ax D 0 := by
  have := PCDerivable.lin (0 : F) 0 h h; simpa using this

theorem pc_add {p q : MvPolynomial σ F} (h1 : PCDerivable Ax D p) (h2 : PCDerivable Ax D q) :
    PCDerivable Ax D (p + q) := by
  have := PCDerivable.lin 1 1 h1 h2; simpa using this

theorem pc_smul (c : F) {p : MvPolynomial σ F} (h : PCDerivable Ax D p) :
    PCDerivable Ax D (c • p) := by
  have := PCDerivable.lin c 0 h h; simpa using this

theorem pc_sub {p q : MvPolynomial σ F} (h1 : PCDerivable Ax D p) (h2 : PCDerivable Ax D q) :
    PCDerivable Ax D (p - q) := by
  have := PCDerivable.lin 1 (-1) h1 h2; simpa [sub_eq_add_neg] using this

theorem pc_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ F) {q : MvPolynomial σ F}
    (h0 : PCDerivable Ax D q) (h : ∀ i ∈ s, PCDerivable Ax D (f i)) :
    PCDerivable Ax D (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pc_zero h0
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact pc_add (h a (mem_insert_self a s)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem pc_mono {Ax : Set (MvPolynomial σ F)} {D D' : ℕ} (hD : D ≤ D') {p : MvPolynomial σ F}
    (h : PCDerivable Ax D p) : PCDerivable Ax D' p := by
  induction h with
  | ax hp hd => exact .ax hp (hd.trans hD)
  | bool i h2 => exact .bool i (h2.trans hD)
  | lin a b _ _ ih1 ih2 => exact .lin a b ih1 ih2
  | mul i _ hd ih => exact .mul i ih (hd.trans hD)

theorem totalDegree_monomial_one (s : σ →₀ ℕ) :
    (monomial s (1 : F)).totalDegree = ∑ i, s i := by
  rw [totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype]; simp

theorem pc_mul_X_pow (a : σ) : ∀ (b : ℕ) {r : MvPolynomial σ F}, PCDerivable Ax D r →
    b + r.totalDegree ≤ D → PCDerivable Ax D (X a ^ b * r)
  | 0, r, h, _ => by simpa using h
  | b + 1, r, h, hd => by
    have ih := pc_mul_X_pow a b h (by omega)
    have e : X a ^ (b + 1) * r = X a * (X a ^ b * r) := by ring
    rw [e]
    refine PCDerivable.mul a ih ?_
    calc (X a * (X a ^ b * r)).totalDegree
        ≤ (X a : MvPolynomial σ F).totalDegree + (X a ^ b * r).totalDegree := totalDegree_mul _ _
      _ ≤ 1 + (b + r.totalDegree) := by
          rw [totalDegree_X]
          exact add_le_add le_rfl ((totalDegree_mul _ _).trans (by rw [totalDegree_X_pow]))
      _ ≤ D := by omega

theorem pc_mul_monomial (s : σ →₀ ℕ) : ∀ (q : MvPolynomial σ F), PCDerivable Ax D q →
    (∑ i, s i) + q.totalDegree ≤ D → PCDerivable Ax D (monomial s 1 * q) := by
  refine Finsupp.induction s ?_ ?_
  · intro q h _; simpa using h
  · intro a b f _ _ ih q h hd
    have hs : ∑ i, (Finsupp.single a b + f) i = b + ∑ i, f i := by
      simp [Finsupp.add_apply, sum_add_distrib, Finsupp.single_apply]
    rw [hs] at hd
    rw [monomial_single_add, mul_assoc]
    refine pc_mul_X_pow a b (ih q h (by omega)) ?_
    have := totalDegree_mul (monomial f (1 : F)) q
    rw [totalDegree_monomial_one] at this
    omega

theorem pc_mul_poly (g : MvPolynomial σ F) {q : MvPolynomial σ F} (h : PCDerivable Ax D q)
    (hd : g.totalDegree + q.totalDegree ≤ D) : PCDerivable Ax D (g * q) := by
  rw [g.as_sum, sum_mul]
  refine pc_sum _ _ h fun s hs => ?_
  have : monomial s (g.coeff s) * q = g.coeff s • (monomial s 1 * q) := by
    rw [smul_eq_C_mul, ← mul_assoc, C_mul_monomial, mul_one]
  rw [this]
  refine pc_smul _ (pc_mul_monomial s q h ?_)
  have h1 := le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (by simp)] at h1
  omega

/-! ## Multilinear uniqueness and Boolean completeness -/

/-- A multilinear polynomial vanishing at every Boolean point is zero. -/
theorem pol_unique (f : Pol σ F) (h : ∀ α : σ → Bool, ev f α = 0) : f = 0 := by
  funext t
  induction ht : t.card using Nat.strong_induction_on generalizing t with
  | _ N ih =>
    have h1 := h fun v => decide (v ∈ t)
    rw [ev_eq_powerset] at h1
    have hA : (univ.filter fun v => decide (v ∈ t) = true) = t := by ext; simp
    rw [hA, ← add_sum_erase _ _ (mem_powerset_self t)] at h1
    have h2 : ∑ u ∈ t.powerset.erase t, f u = 0 := by
      refine sum_eq_zero fun u hu => ?_
      obtain ⟨hne, hut⟩ := mem_erase.1 hu
      exact ih u.card (ht ▸ card_lt_card (ssubset_of_subset_of_ne (mem_powerset.1 hut) hne)) u rfl
    rw [h2, add_zero] at h1
    exact h1

/-- A monomial reduces to its multilinear part modulo the Boolean axioms, in degree `D`. -/
theorem mono_reduce (hD : 2 ≤ D) (h0 : PCDerivable Ax D 0) :
    ∀ N (s : σ →₀ ℕ), ∑ i, s i = N → N ≤ D →
      PCDerivable Ax D (monomial s (1 : F) - ∏ i ∈ s.support, X i) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro s hsN hN
    by_cases hall : ∀ i, s i ≤ 1
    · have : monomial s (1 : F) = ∏ i ∈ s.support, X i := by
        rw [monomial_eq, C_1, one_mul, Finsupp.prod]
        refine prod_congr rfl fun i hi => ?_
        have : s i = 1 := by have := hall i; have := Finsupp.mem_support_iff.1 hi; omega
        rw [this, pow_one]
      rw [this, sub_self]; exact h0
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    set u := s - Finsupp.single i 2 with hu
    set s' := u + Finsupp.single i 1 with hs'
    have hsu : s = u + Finsupp.single i 2 := by
      ext k; by_cases hk : k = i
      · subst hk; simp [hu]; omega
      · simp [hu, Ne.symm hk]
    have hsum : ∀ c : ℕ, ∑ k, (u + Finsupp.single i c) k = ∑ k, u k + c := by
      intro c; simp [Finsupp.add_apply, sum_add_distrib, Finsupp.single_apply]
    have hsupp : s'.support = s.support := by
      ext k; simp only [Finsupp.mem_support_iff, hs']
      rw [hsu]
      by_cases hk : k = i
      · subst hk; simp
      · simp [Ne.symm hk]
    have hdeg : ∑ k, u k + 2 = N := by rw [← hsum, ← hsu, hsN]
    have step1 : PCDerivable Ax D (monomial s (1 : F) - monomial s' 1) := by
      have e : monomial s (1 : F) - monomial s' 1 = monomial u 1 * (X i ^ 2 - X i) := by
        have e1 : monomial (u + Finsupp.single i 2) (1 : F) = monomial u 1 * X i ^ 2 := by
          rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
        have e2 : monomial (u + Finsupp.single i 1) (1 : F) = monomial u 1 * X i := by
          rw [X, monomial_mul_monomial, one_mul]
        rw [hsu, hs', e1, e2]
        ring
      rw [e]
      refine pc_mul_monomial u _ (.bool i hD) ?_
      have : (X i ^ 2 - X i : MvPolynomial σ F).totalDegree ≤ 2 :=
        (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X_pow]) (by rw [totalDegree_X]; omega))
      omega
    have step2 := ih (∑ k, u k + 1) (by omega) s' (hsum 1) (by omega)
    rw [hsupp] at step2
    have := pc_add step1 step2
    simpa using this

/-- **Boolean completeness.** A polynomial of degree `≤ D` (`D ≥ 2`) vanishing at every Boolean
point is derivable in degree `D` (from the Boolean axioms alone). -/
theorem bool_complete (hD : 2 ≤ D) (h0 : PCDerivable Ax D 0) {g : MvPolynomial σ F}
    (hg : g.totalDegree ≤ D) (hv : ∀ α : σ → Bool, eval (fun v => bval F (α v)) g = 0) :
    PCDerivable Ax D g := by
  have hML : ML g = 0 := pol_unique _ fun α => by rw [ev_ML, hv]
  -- the multilinear part of `g` is `∑_t ML g t • ∏_{i∈t} X i = 0`
  have hG : ∑ s ∈ g.support, g.coeff s • ∏ i ∈ s.support, (X i : MvPolynomial σ F) = 0 := by
    have : ∑ s ∈ g.support, g.coeff s • ∏ i ∈ s.support, (X i : MvPolynomial σ F) =
        ∑ t : Finset σ, ML g t • ∏ i ∈ t, (X i : MvPolynomial σ F) := by
      simp only [ML_apply, sum_smul, ite_smul, zero_smul]
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [sum_ite_eq]; simp
    rw [this, hML]; simp
  have e : g = ∑ s ∈ g.support, g.coeff s • (monomial s 1 - ∏ i ∈ s.support, X i) := by
    simp only [smul_sub, sum_sub_distrib, hG, sub_zero]
    conv_lhs => rw [g.as_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e]
  refine pc_sum _ _ h0 fun s hs => pc_smul _ (mono_reduce hD h0 _ s rfl ?_)
  have h1 := le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (by simp)] at h1
  omega

theorem pc_zero_of_var (i : σ) (hD : 2 ≤ D) : PCDerivable Ax D 0 := pc_zero (.bool i hD)

/-! ## Clause polynomials -/

theorem totalDegree_clausePoly_le (C : Finset (σ × Bool)) :
    (clausePoly F C).totalDegree ≤ C.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ l ∈ C, (if l.2 then 1 - X l.1 else X l.1 : MvPolynomial σ F).totalDegree
      ≤ ∑ _l ∈ C, 1 := sum_le_sum fun l _ => by
        split_ifs
        · exact (totalDegree_sub _ _).trans (max_le (by simp) (by rw [totalDegree_X]))
        · rw [totalDegree_X]
    _ = C.card := by simp

theorem eval_clausePoly_one (C : Finset (σ × Bool)) (α : σ → Bool) (h : ∀ l ∈ C, α l.1 ≠ l.2) :
    eval (fun v => bval F (α v)) (clausePoly F C) = 1 := by
  simp only [clausePoly, map_prod]
  refine prod_eq_one fun l hl => ?_
  have := h l hl
  rcases l with ⟨v, b⟩
  cases b <;> cases hv : α v <;> simp_all [bval]

/-- The Boolean value of a clause polynomial only depends on the variables of the clause. -/
theorem eval_clausePoly_congr (C : Finset (σ × Bool)) {α β : σ → Bool}
    (h : ∀ l ∈ C, α l.1 = β l.1) :
    eval (fun v => bval F (α v)) (clausePoly F C) = eval (fun v => bval F (β v)) (clausePoly F C) := by
  simp only [clausePoly, map_prod]
  refine prod_congr rfl fun l hl => ?_
  split_ifs <;> simp [h l hl]

/-! ## Local completeness for canonical CNFs -/

/-- **Local completeness.** If `g` has degree `≤ D` with `k ≤ D`, `2 ≤ D`, its Boolean values only
depend on `x_{S j}`, and it vanishes wherever `P(x_{S j}) = y j`, then `g` is derivable in degree
`D` from the canonical clauses of output `j`. -/
theorem local_complete {k n m : ℕ} (P : (Fin k → Bool) → Bool) (S : WiringK k n m)
    (y : Fin m → Bool) (j : Fin m) (hk : k ≤ D) (hD : 2 ≤ D)
    (h0 : PCDerivable (clausePoly F '' canonCNFk P S y) D 0) {g : MvPolynomial (Fin n) F}
    (hgd : g.totalDegree ≤ D)
    (hloc : ∀ α β : Fin n → Bool, (∀ p, α (S j p) = β (S j p)) →
      eval (fun v => bval F (α v)) g = eval (fun v => bval F (β v)) g)
    (hg : ∀ α : Fin n → Bool, P (fun p => α (S j p)) = y j → eval (fun v => bval F (α v)) g = 0) :
    PCDerivable (clausePoly F '' canonCNFk P S y) D g := by
  classical
  set Z := univ.filter fun z : Fin k → Bool => P z ≠ y j
  let pt : (Fin k → Bool) → Fin n → Bool := fun z v => if h : ∃ p, S j p = v then z h.choose else false
  have hpt : ∀ z p, pt z (S j p) = z p := by
    intro z p
    have h : ∃ p', S j p' = S j p := ⟨p, rfl⟩
    simp only [pt, h, ↓reduceDIte]
    rw [(S j).injective h.choose_spec]
  let Cz : (Fin k → Bool) → Clause (Fin n) := fun z => univ.image fun p => (S j p, !z p)
  let c : (Fin k → Bool) → F := fun z => eval (fun v => bval F (pt z v)) g
  set Sg := ∑ z ∈ Z, c z • clausePoly F (Cz z) with hSg
  have hCz : ∀ z ∈ Z, clausePoly F (Cz z) ∈ clausePoly F '' canonCNFk P S y := by
    intro z hz
    exact ⟨Cz z, ⟨j, z, (mem_filter.1 hz).2, rfl⟩, rfl⟩
  have hCzdeg : ∀ z, (clausePoly F (Cz z)).totalDegree ≤ k := fun z =>
    (totalDegree_clausePoly_le _).trans (card_image_le.trans (by simp))
  -- the clause polynomial of `z` is the indicator of `x_{S j} = z`
  have hind : ∀ z (α : Fin n → Bool), eval (fun v => bval F (α v)) (clausePoly F (Cz z)) =
      if (fun p => α (S j p)) = z then 1 else 0 := by
    intro z α
    split_ifs with he
    · refine eval_clausePoly_one _ _ fun l hl => ?_
      obtain ⟨p, -, rfl⟩ := mem_image.1 hl
      have := congrFun he p
      simp only at this ⊢
      rw [this]; cases z p <;> simp
    · obtain ⟨p, hp⟩ := Function.ne_iff.1 he
      refine (eval_clausePoly _ _).2 ⟨(S j p, !z p), mem_image.2 ⟨p, mem_univ _, rfl⟩, ?_⟩
      simp only at hp ⊢
      cases h1 : α (S j p) <;> cases h2 : z p <;> simp_all
  -- `g − Sg` vanishes on the cube
  have hvan : ∀ α : Fin n → Bool, eval (fun v => bval F (α v)) (g - Sg) = 0 := by
    intro α
    set z0 := fun p => α (S j p)
    have hgα : eval (fun v => bval F (α v)) g = c z0 := hloc _ _ fun p => (hpt z0 p).symm
    rw [map_sub, hSg, map_sum]
    simp only [smul_eq_C_mul, map_mul, eval_C, hind, mul_ite, mul_one, mul_zero, sum_ite_eq]
    rw [hgα]
    split_ifs with hz
    · ring
    · have : P z0 = y j := by simpa [Z] using hz
      rw [← hgα, hg α this]; ring
  have hdeg : (g - Sg).totalDegree ≤ D :=
    (totalDegree_sub _ _).trans (max_le hgd (totalDegree_finsetSum_le fun z _ =>
      (totalDegree_smul_le _ _).trans ((hCzdeg z).trans hk)))
  convert pc_add (bool_complete hD h0 hdeg hvan)
    (pc_sum _ _ h0 fun z hz => pc_smul (c z) (.ax (hCz z hz) ((hCzdeg z).trans hk))) using 1
  rw [hSg]; ring

/-! ## Substitution -/

section Subst

variable {τ : Type*} [Fintype τ] [DecidableEq τ]

theorem eval_bind₁' (ψ : τ → MvPolynomial σ F) (f : σ → F) (p : MvPolynomial τ F) :
    eval f (bind₁ ψ p) = eval (fun v => eval f (ψ v)) p :=
  eval₂Hom_bind₁ (RingHom.id F) f ψ p

theorem totalDegree_bind₁_le (ψ : τ → MvPolynomial σ F) {e : ℕ}
    (he : ∀ v, (ψ v).totalDegree ≤ e) (p : MvPolynomial τ F) :
    (bind₁ ψ p).totalDegree ≤ e * p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun s hs => ?_
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  have h1 := le_totalDegree hs
  calc ∑ i ∈ s.support, (ψ i ^ s i).totalDegree ≤ ∑ i ∈ s.support, s i * e :=
        sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (he i))
    _ = e * s.sum (fun _ e => e) := by
        rw [Finsupp.sum, mul_sum]; exact sum_congr rfl fun i _ => mul_comm _ _
    _ ≤ e * p.totalDegree := Nat.mul_le_mul_left _ h1

/-- **Substitution.** Replacing every variable `v` by a polynomial `ψ v` of degree `≤ e` maps a
degree-`D` derivation from `Ax'` to a degree-`D'` derivation from `Ax`, provided `eD ≤ D'` and
the substituted axioms and Boolean axioms are derivable in degree `D'`. -/
theorem pc_subst {Ax' : Set (MvPolynomial τ F)} {Ax : Set (MvPolynomial σ F)}
    (ψ : τ → MvPolynomial σ F) {e D D' : ℕ} (he : ∀ v, (ψ v).totalDegree ≤ e) (hD : e * D ≤ D')
    (hax : ∀ f ∈ Ax', f.totalDegree ≤ D → PCDerivable Ax D' (bind₁ ψ f))
    (hbool : 2 ≤ D → ∀ v, PCDerivable Ax D' (ψ v ^ 2 - ψ v)) {p : MvPolynomial τ F}
    (h : PCDerivable Ax' D p) : PCDerivable Ax D' (bind₁ ψ p) := by
  induction h with
  | ax hp hd => exact hax _ hp hd
  | bool i h2 => simpa using hbool h2 i
  | lin a b _ _ ih1 ih2 => simpa using PCDerivable.lin a b ih1 ih2
  | @mul p i _ hd ih =>
    rw [map_mul, bind₁_X_right]
    by_cases hp : p = 0
    · subst hp; simpa using ih
    have hdeg : p.totalDegree + 1 ≤ D := by
      rw [totalDegree_mul_of_isDomain (X_ne_zero i) hp, totalDegree_X] at hd; omega
    refine pc_mul_poly _ ih ?_
    have := totalDegree_bind₁_le ψ he p
    calc (ψ i).totalDegree + (bind₁ ψ p).totalDegree ≤ e + e * p.totalDegree :=
          add_le_add (he i) this
      _ = e * (p.totalDegree + 1) := by ring
      _ ≤ e * D := Nat.mul_le_mul_left _ hdeg
      _ ≤ D' := hD

end Subst

end PCLower
