import MajXor
import PCSubst

/-! # PC degree lower bounds for MAJ5∘XOR_r and for the learner's extended CSP

* `stifled2_majXor`: MAJ5∘XOR_r is 2-stifled for every `r ≥ 1` (two positions touch at most two
  blocks; the other three blocks are set to parity `b`).
* `majXor_pc_degree` (Lemma G at arity `k = 5r`): on a wiring with `|N(T)| ≥ (5r−1−ε)|T|` for
  `|T| ≤ s` and variable degree `≤ d₀`, every PC refutation (any field) of the canonical CNF of
  MAJ5∘XOR_r has degree `> B := (1−2ε)s / (6 d₀ C(5r−1, 2))`. For `r = 3`, `ε = 1/4`:
  `> s/(1092 d₀)` (`majXor3_pc_degree`).
* **Transfer to the extended CSP** (substitute `z_{j,t} := XOR of block t`, `parPoly`):
  `ext_to_x_field`: a degree-`D` refutation of the extended CNF gives a degree-`r·max(D,5)`
  refutation of the canonical CNF (any field); `ext_to_x_char2`: in characteristic 2 (the
  substitution is linear) degree `max(D, 5r)`.
* `ext_pc_degree_char2`: under the hypotheses of Lemma G every char-2 PC refutation of the
  extended CNF has degree `> B`; `ext_pc_degree_field`: over any field, a degree-`D` refutation
  has `r·max(D,5) > B`.
-/

set_option linter.unusedSectionVars false

namespace MajXor

open Finset MvPolynomial HardHalf PCLower

/-! ## 2-stifling -/

theorem maj5_of_three (w : Fin 5 → Bool) (b : Bool) (A : Finset (Fin 5)) (hA : 3 ≤ A.card)
    (h : ∀ t ∈ A, w t = b) : maj5 w = b := by
  cases b
  · have hsub : (univ.filter fun k => w k = true) ⊆ univ \ A := by
      intro k hk
      simp only [mem_filter, mem_univ, true_and] at hk
      refine mem_sdiff.2 ⟨mem_univ _, fun hkA => ?_⟩
      rw [h k hkA] at hk; exact Bool.false_ne_true hk
    have := card_le_card hsub
    rw [card_sdiff_of_subset (subset_univ _)] at this
    simp only [card_univ, Fintype.card_fin] at this
    simp only [maj5, decide_eq_false_iff_not, not_le]; omega
  · have hsub : A ⊆ univ.filter fun k => w k = true := by
      intro k hk; simp [h k hk]
    have := card_le_card hsub
    simp only [maj5, decide_eq_true_eq]; omega

/-- **MAJ5∘XOR_r is 2-stifled** (`r ≥ 1`). -/
theorem stifled2_majXor {r : ℕ} (hr : 1 ≤ r) : Stifled2 (5 * r) (majXor r) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  intro B hB b
  let bo : Fin (5 * (r' + 1)) → Fin 5 := fun p => (finProdFinEquiv.symm p).1
  set U := univ \ B.image bo
  have hU : 3 ≤ U.card := by
    have h1 : (B.image bo).card ≤ 2 := card_image_le.trans hB.le
    rw [card_sdiff_of_subset (subset_univ _)]
    simp only [card_univ, Fintype.card_fin]; omega
  refine ⟨fun p => if (finProdFinEquiv.symm p).2.val = 0 then b else false, fun x hx => ?_⟩
  refine maj5_of_three _ b U hU fun t ht => ?_
  simp only [blk]
  have : (fun i => x (bpos (r' + 1) t i)) = fun i : Fin (r' + 1) => if i.val = 0 then b else false := by
    funext i
    have hnot : bpos (r' + 1) t i ∉ B := by
      intro hm
      apply (mem_sdiff.1 ht).2
      exact mem_image.2 ⟨_, hm, by simp only [bo, bpos, Equiv.symm_apply_apply]⟩
    rw [hx _ hnot]
    simp only [bpos, Equiv.symm_apply_apply]
  rw [this, par_single]

/-! ## The parity polynomial -/

section ParPoly

variable {σ : Type*} {F : Type*} [Field F]

/-- The parity of `x_{v 0}, …, x_{v (r−1)}` as a polynomial: `a ⊕ b = a + b − 2ab`. -/
noncomputable def parPoly (F : Type*) [Field F] : {r : ℕ} → (Fin r → σ) → MvPolynomial σ F
  | 0, _ => 0
  | _ + 1, v => X (v 0) + parPoly F (fun i => v i.succ) -
      (2 : F) • (X (v 0) * parPoly F (fun i => v i.succ))

theorem bval_xor (a b : Bool) :
    bval F (xor a b) = bval F a + bval F b - 2 * (bval F a * bval F b) := by
  cases a <;> cases b <;> norm_num [bval]

theorem eval_parPoly : ∀ {r : ℕ} (v : Fin r → σ) (α : σ → Bool),
    eval (fun u => bval F (α u)) (parPoly F v) = bval F (par fun i => α (v i))
  | 0, v, α => by simp [parPoly, par, bval]
  | r + 1, v, α => by
    simp only [parPoly, par, map_sub, map_add, eval_X, smul_eq_C_mul, map_mul, eval_C,
      eval_parPoly (fun i => v i.succ) α, bval_xor]

theorem totalDegree_parPoly : ∀ {r : ℕ} (v : Fin r → σ), (parPoly F v).totalDegree ≤ r
  | 0, v => by simp [parPoly]
  | r + 1, v => by
    have ih : (parPoly F (fun i => v i.succ)).totalDegree ≤ r := totalDegree_parPoly _
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le (by rw [totalDegree_X]; omega) (by omega))) ((totalDegree_smul_le _ _).trans
      ((totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega))))

/-- In characteristic 2 the parity polynomial is linear. -/
theorem totalDegree_parPoly_char2 (h2 : (2 : F) = 0) :
    ∀ {r : ℕ} (v : Fin r → σ), (parPoly F v).totalDegree ≤ 1
  | 0, v => by simp [parPoly]
  | r + 1, v => by
    simp only [parPoly, h2, zero_smul, sub_zero]
    exact (totalDegree_add _ _).trans (max_le (by rw [totalDegree_X])
      (totalDegree_parPoly_char2 h2 _))

end ParPoly

/-! ## Substituting the parity bits -/

section Transfer

variable {F : Type*} [Field F] {n m : ℕ}

/-- The substitution `x_i ↦ x_i`, `z_{j,t} ↦ parPoly(block t of S j)`. -/
noncomputable def psi (F : Type*) [Field F] (r : ℕ) (S : WiringK (5 * r) n m) :
    Fin (n + m * 5) → MvPolynomial (Fin n) F :=
  Fin.addCases (motive := fun _ => MvPolynomial (Fin n) F) (fun i => X i)
    (fun c => parPoly F fun i => S (finProdFinEquiv.symm c).1 (bpos r (finProdFinEquiv.symm c).2 i))

theorem eval_psi (r : ℕ) (S : WiringK (5 * r) n m) (α : Fin n → Bool) (v : Fin (n + m * 5)) :
    eval (fun u => bval F (α u)) (psi F r S v) = bval F (extend r (fun j p => S j p) α v) := by
  refine Fin.addCases (fun i => ?_) (fun c => ?_) v
  · simp [psi, extend]
  · simp only [psi, extend, Fin.addCases_right, eval_parPoly, blk]

theorem totalDegree_psi_le (r : ℕ) (hr : 1 ≤ r) (S : WiringK (5 * r) n m) (v : Fin (n + m * 5)) :
    (psi F r S v).totalDegree ≤ r := by
  refine Fin.addCases (fun i => ?_) (fun c => ?_) v
  · simp only [psi, Fin.addCases_left]; rw [totalDegree_X]; exact hr
  · simp only [psi, Fin.addCases_right]; exact totalDegree_parPoly _

theorem totalDegree_psi_char2 (h2 : (2 : F) = 0) (r : ℕ) (S : WiringK (5 * r) n m)
    (v : Fin (n + m * 5)) : (psi F r S v).totalDegree ≤ 1 := by
  refine Fin.addCases (fun i => ?_) (fun c => ?_) v
  · simp only [psi, Fin.addCases_left]; rw [totalDegree_X]
  · simp only [psi, Fin.addCases_right]; exact totalDegree_parPoly_char2 h2 _

/-- The extended CNF (canonical CNF of the extended CSP). -/
def extCNF (r : ℕ) (S : WiringK (5 * r) n m) (y : Fin m → Bool) :
    Set (Clause (Fin (n + m * 5))) :=
  canonCNF (extP r m) (extS r fun j p => S j p) (extY y)

/-- A canonical clause of output `c` holds wherever output `c` holds. -/
theorem canon_clause_zero {N M : ℕ} {P : Fin M → (Fin 5 → Bool) → Bool} {S : Fin M → Fin 5 → Fin N}
    {y : Fin M → Bool} {c : Fin M} {z : Fin 5 → Bool} (hz : P c z ≠ y c) {β : Fin N → Bool}
    (hβ : P c (fun q => β (S c q)) = y c) :
    eval (fun v => bval F (β v)) (clausePoly F (univ.image fun q => (S c q, !z q))) = 0 := by
  have hne : (fun q => β (S c q)) ≠ z := fun e => hz (e ▸ hβ)
  obtain ⟨q, hq⟩ := Function.ne_iff.1 hne
  refine (eval_clausePoly _ _).2 ⟨(S c q, !z q), mem_image.2 ⟨q, mem_univ _, rfl⟩, ?_⟩
  simp only at hq ⊢
  cases h1 : β (S c q) <;> cases h2 : z q <;> simp_all

theorem eval_bind_psi (r : ℕ) (S : WiringK (5 * r) n m) (α : Fin n → Bool)
    (f : MvPolynomial (Fin (n + m * 5)) F) :
    eval (fun u => bval F (α u)) (bind₁ (psi F r S) f) =
      eval (fun v => bval F (extend r (fun j p => S j p) α v)) f := by
  rw [eval_bind₁']
  simp only [eval_psi]

/-- **Transfer (general form).** If every `ψ v` has degree `≤ e`, `eD ≤ D'`, `5e ≤ D'`,
`5r ≤ D'`, `2 ≤ D'`, then a degree-`D` refutation of the extended CNF gives a degree-`D'`
refutation of the canonical CNF of MAJ5∘XOR_r. -/
theorem ext_to_x (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ 4) (S : WiringK (5 * r) n m) (y : Fin m → Bool)
    {e D D' : ℕ} (he : ∀ v, (psi F r S v).totalDegree ≤ e) (hD : e * D ≤ D') (h5e : 5 * e ≤ D')
    (h5r : 5 * r ≤ D') (h2 : 2 ≤ D')
    (hext : PCRefutes (clausePoly F '' extCNF r S y) D) :
    PCRefutes (clausePoly F '' canonCNFk (majXor r) S y) D' := by
  set Ax := clausePoly F '' canonCNFk (majXor r) S y
  rcases Nat.eq_zero_or_pos m with hm | hm
  · -- no outputs: the extended CNF is empty, hence satisfiable
    subst hm
    exfalso
    refine pc_sound (fun _ => false) ?_ hext
    rintro _ ⟨C, ⟨c, -⟩, -⟩
    exact c.elim0
  have h0 : PCDerivable Ax D' 0 := pc_zero_of_var (S ⟨0, hm⟩ ⟨0, by omega⟩) h2
  have := pc_subst (Ax := Ax) (psi F r S) he hD ?_ ?_ hext
  · rw [map_one] at this; exact this
  · -- the substituted clauses
    rintro _ ⟨C, ⟨c, z, hz, rfl⟩, rfl⟩ -
    have hdeg : (bind₁ (psi F r S) (clausePoly F (univ.image fun q => (extS r (fun j p => S j p) c q, !z q)))).totalDegree ≤ D' := by
      refine (totalDegree_bind₁_le _ he _).trans ?_
      have : (clausePoly F (univ.image fun q => (extS r (fun j p => S j p) c q, !z q))).totalDegree ≤ 5 :=
        (totalDegree_clausePoly_le _).trans (card_image_le.trans (by simp))
      calc e * _ ≤ e * 5 := Nat.mul_le_mul_left _ this
        _ ≤ D' := by omega
    rcases out_cases c with ⟨j, t, rfl⟩ | ⟨j, rfl⟩
    · -- check clauses vanish on the whole cube
      refine bool_complete h2 h0 hdeg fun α => ?_
      rw [eval_bind_psi]
      refine canon_clause_zero hz ?_
      have := extend_sat r hr (fun j p => S j p) α (cOut m j t)
      rwa [extY_c, ← extY_c y j t] at this
    · -- main clauses: local completeness at output `j`
      refine local_complete (majXor r) S y j (by omega) h2 h0 hdeg (fun α β hαβ => ?_) (fun α hα => ?_)
      · rw [eval_bind_psi, eval_bind_psi]
        refine eval_clausePoly_congr _ fun l hl => ?_
        obtain ⟨q, -, rfl⟩ := mem_image.1 hl
        simp only [extS_m, extend_z]
        congr 2
        funext p
        exact hαβ p
      · rw [eval_bind_psi]
        refine canon_clause_zero hz ?_
        rw [extP_m, extS_m, extY_m, ← hα]
        simp only [extend_z, majXor]
  · -- the substituted Boolean axioms
    intro _ v
    refine bool_complete h2 h0 ((totalDegree_sub _ _).trans (max_le ((totalDegree_pow _ _).trans
      (by have := he v; omega)) ((he v).trans (by omega)))) fun α => ?_
    rw [map_sub, map_pow, eval_psi]
    cases extend r (fun j p => S j p) α v <;> simp [bval]

/-- **Transfer over any field**: degree `D` on the extended CNF gives degree `r·max(D,5)` on the
canonical CNF. -/
theorem ext_to_x_field (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ 4) (S : WiringK (5 * r) n m)
    (y : Fin m → Bool) {D : ℕ} (hext : PCRefutes (clausePoly F '' extCNF r S y) D) :
    PCRefutes (clausePoly F '' canonCNFk (majXor r) S y) (r * max D 5) :=
  ext_to_x r hr1 hr S y (fun v => totalDegree_psi_le r hr1 S v)
    (Nat.mul_le_mul_left _ (le_max_left _ _))
    (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (le_max_right _ _))
    (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (le_max_right _ _))
    (by have := Nat.mul_le_mul hr1 (le_max_right D 5); omega) hext

/-- **Transfer in characteristic 2** (the substitution is linear): degree `D` on the extended CNF
gives degree `max(D, 5r)` on the canonical CNF. -/
theorem ext_to_x_char2 (h2F : (2 : F) = 0) (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ 4)
    (S : WiringK (5 * r) n m) (y : Fin m → Bool) {D : ℕ}
    (hext : PCRefutes (clausePoly F '' extCNF r S y) D) :
    PCRefutes (clausePoly F '' canonCNFk (majXor r) S y) (max D (5 * r)) :=
  ext_to_x r hr1 hr S y (e := 1) (fun v => totalDegree_psi_char2 h2F r S v) (by simp)
    (by have := le_max_right D (5 * r); omega) (le_max_right _ _)
    (by have := le_max_right D (5 * r); omega) hext

end Transfer

/-! ## Degree lower bounds -/

section Bounds

variable {n m : ℕ}

/-- **Lemma G for MAJ5∘XOR_r** (arity `k = 5r`). -/
theorem majXor_pc_degree (F : Type*) [Field F] {r : ℕ} (hr : 1 ≤ r) (S : WiringK (5 * r) n m)
    (y : Fin m → Bool) {ε : ℝ} (hε : ε < 1 / 2) {s d₀ : ℕ} (hs : 2 ≤ s) (hd₀ : 1 ≤ d₀)
    (hexp : ∀ T : Finset (Fin m), T.card ≤ s →
      (((5 * r : ℕ) : ℝ) - 1 - ε) * T.card ≤ (nbhdK S T).card)
    (hdeg : ∀ v, (univ.filter fun q : Fin m × Fin (5 * r) => S q.1 q.2 = v).card ≤ d₀)
    (hkb : ((5 * r : ℕ) : ℝ) ≤ (1 - 2 * ε) * s / (6 * d₀ * (5 * r - 1).choose 2))
    {D : ℕ} (hD : PCRefutes (clausePoly F '' canonCNFk (majXor r) S y) D) :
    (1 - 2 * ε) * s / (6 * d₀ * (5 * r - 1).choose 2) < D :=
  lemmaG_degree F (by omega) (stifled2_majXor hr) S y hε hs hd₀ hexp hdeg hkb hD

/-- **The learner's extended CNF, characteristic 2** (e.g. `ZMod 2`): under the hypotheses of
Lemma G every PC refutation has degree `> B = (1−2ε)s / (6 d₀ C(5r−1,2))`. -/
theorem ext_pc_degree_char2 (F : Type*) [Field F] (h2F : (2 : F) = 0) {r : ℕ} (hr : 1 ≤ r)
    (hr4 : r ≤ 4) (S : WiringK (5 * r) n m) (y : Fin m → Bool) {ε : ℝ} (hε : ε < 1 / 2)
    {s d₀ : ℕ} (hs : 2 ≤ s) (hd₀ : 1 ≤ d₀)
    (hexp : ∀ T : Finset (Fin m), T.card ≤ s →
      (((5 * r : ℕ) : ℝ) - 1 - ε) * T.card ≤ (nbhdK S T).card)
    (hdeg : ∀ v, (univ.filter fun q : Fin m × Fin (5 * r) => S q.1 q.2 = v).card ≤ d₀)
    (hkb : ((5 * r : ℕ) : ℝ) ≤ (1 - 2 * ε) * s / (6 * d₀ * (5 * r - 1).choose 2))
    {D : ℕ} (hD : PCRefutes (clausePoly F '' extCNF r S y) D) :
    (1 - 2 * ε) * s / (6 * d₀ * (5 * r - 1).choose 2) < D := by
  have h := majXor_pc_degree F hr S y hε hs hd₀ hexp hdeg hkb (ext_to_x_char2 h2F r hr hr4 S y hD)
  rcases le_total D (5 * r) with hle | hle
  · rw [max_eq_right hle] at h; linarith
  · rwa [max_eq_left hle] at h

/-- **The learner's extended CNF, any field**: every PC refutation of degree `D` has
`r·max(D,5) > B`. -/
theorem ext_pc_degree_field (F : Type*) [Field F] {r : ℕ} (hr : 1 ≤ r) (hr4 : r ≤ 4)
    (S : WiringK (5 * r) n m) (y : Fin m → Bool) {ε : ℝ} (hε : ε < 1 / 2)
    {s d₀ : ℕ} (hs : 2 ≤ s) (hd₀ : 1 ≤ d₀)
    (hexp : ∀ T : Finset (Fin m), T.card ≤ s →
      (((5 * r : ℕ) : ℝ) - 1 - ε) * T.card ≤ (nbhdK S T).card)
    (hdeg : ∀ v, (univ.filter fun q : Fin m × Fin (5 * r) => S q.1 q.2 = v).card ≤ d₀)
    (hkb : ((5 * r : ℕ) : ℝ) ≤ (1 - 2 * ε) * s / (6 * d₀ * (5 * r - 1).choose 2))
    {D : ℕ} (hD : PCRefutes (clausePoly F '' extCNF r S y) D) :
    (1 - 2 * ε) * s / (6 * d₀ * (5 * r - 1).choose 2) < ((r * max D 5 : ℕ) : ℝ) :=
  majXor_pc_degree F hr S y hε hs hd₀ hexp hdeg hkb (ext_to_x_field r hr hr4 S y hD)

/-- **r = 3, ε = 1/4**: on wirings with `|N(T)| ≥ 55|T|/4` for `|T| ≤ s`, variable degree
`≤ d₀` and `16380 d₀ ≤ s`, every PC refutation of the canonical CNF of MAJ5∘XOR_3 has degree
`> s/(1092 d₀)`, and so has every char-2 refutation of the learner's extended CNF. -/
theorem majXor3_pc_degree (F : Type*) [Field F] (S : WiringK 15 n m) (y : Fin m → Bool)
    {s d₀ : ℕ} (hd₀ : 1 ≤ d₀) (hs : 16380 * d₀ ≤ s)
    (hexp : ∀ T : Finset (Fin m), T.card ≤ s → (55 / 4 : ℝ) * T.card ≤ (nbhdK S T).card)
    (hdeg : ∀ v, (univ.filter fun q : Fin m × Fin 15 => S q.1 q.2 = v).card ≤ d₀) :
    (∀ D, PCRefutes (clausePoly F '' canonCNFk (majXor 3) S y) D → (s : ℝ) / (1092 * d₀) < D) ∧
      ((2 : F) = 0 → ∀ D, PCRefutes (clausePoly F '' extCNF 3 S y) D → (s : ℝ) / (1092 * d₀) < D) := by
  have hC : ((5 * 3 - 1).choose 2 : ℝ) = 91 := by norm_num [Nat.choose]
  have hd : (1 : ℝ) ≤ d₀ := by exact_mod_cast hd₀
  have hsr : (16380 * d₀ : ℝ) ≤ s := by exact_mod_cast hs
  have hexp' : ∀ T : Finset (Fin m), T.card ≤ s →
      (((5 * 3 : ℕ) : ℝ) - 1 - 1 / 4) * T.card ≤ (nbhdK S T).card := by
    intro T hT; have := hexp T hT; norm_num at this ⊢; linarith
  have hkb : ((5 * 3 : ℕ) : ℝ) ≤ (1 - 2 * (1 / 4 : ℝ)) * s / (6 * d₀ * (5 * 3 - 1).choose 2) := by
    rw [hC, le_div_iff₀ (by positivity)]; push_cast; nlinarith
  have hB : (1 - 2 * (1 / 4 : ℝ)) * s / (6 * d₀ * (5 * 3 - 1).choose 2) = s / (1092 * d₀) := by
    rw [hC]; field_simp; ring
  have hs2 : 2 ≤ s := by omega
  refine ⟨fun D hD => ?_, fun h2F D hD => ?_⟩
  · have := majXor_pc_degree F (r := 3) (by norm_num) S y (ε := 1 / 4) (by norm_num) hs2 hd₀ hexp'
      hdeg hkb hD
    rwa [hB] at this
  · have := ext_pc_degree_char2 F h2F (r := 3) (by norm_num) (by norm_num) S y (ε := 1 / 4)
      (by norm_num) hs2 hd₀ hexp' hdeg hkb hD
    rwa [hB] at this

end Bounds

end MajXor
