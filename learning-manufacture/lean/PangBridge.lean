import LemmaGScaffold
import PCSubst
import MajXorScaffold
import ResXor.Main

/-! # `PangDegreeSize` holds: bridge to Attia Ahmed's formalisation of Pang's Theorem 1.1

Pang (arXiv 2610.00837, Thm 1.1 at `p = 2`, `r = 1`) is machine-checked by Attia Ahmed in
`ResXor` (github.com/Attia-Ahmed/resxor-degree-size, commit `108c04e`, Apache-2.0), pulled in as
a pinned Lake dependency. Ahmed's lines are lists of `ResXor.LinEq`, his PC is `StdPCDerivable`
from `QF F` (Boolean axioms and multilinear clause polynomials); ours are `Finset`s
(`ResLin`), with `PCRefutes (clausePoly _ '' Ax)`. This file translates, with no loss:

* `toL`: a linear clause of ours as one of Ahmed's (`A.toList`, each `(c, a)` as `⟨c, a⟩`);
  `mem_toL`: same equations.
* `std_to_pc`: every `StdPCDerivable D (QF F) p` is `PCDerivable (clausePoly _ '' Ax) D p` for
  `F = axList Ax` (each Ahmed clause axiom agrees with our clause polynomial on the cube, and
  `bool_complete` bridges the two); hence `¬ PCRefutes` gives `¬ StdPCDerivable D (QF F) 1`.
* `resLin_simulate`: Ahmed's Pang simulation (Prop. 5.1: `transfer`, `good_axiom`,
  `good_of_sub`, and `good_lincomb'` below, his `good_lincomb` with list shapes replaced by
  membership) run directly on `ResLin` derivations. No proof translation is needed: the
  approximators of Ahmed's common-annihilator theorem are indexed by `l.map toL`, which has
  exactly `l.length` lines, so the size factor is `1`.
* **`pangDegreeSize_holds : PangDegreeSize`**, and the now unconditional
  `resLin_hardness_random_unconditional`.
-/

set_option linter.unusedSectionVars false

namespace PCLower

open Finset MvPolynomial HardHalf OrderNecessity OrderNecessity.GoldLocal

variable {n : ℕ}

/-! ## Clauses -/

/-- An affine equation `lin c x = a` of ours as Ahmed's `⟨c, a⟩`. -/
def toEq (p : (Fin n → ZMod 2) × ZMod 2) : ResXor.LinEq n := ⟨p.1, p.2⟩

/-- A linear clause of ours as one of Ahmed's. -/
noncomputable def toL (A : HardHalf.LinClause n) : ResXor.LinClause n := A.toList.map toEq

theorem mem_toL {A : HardHalf.LinClause n} {e : ResXor.LinEq n} :
    e ∈ toL A ↔ (e.coef, e.rhs) ∈ A := by
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    simpa [toEq] using Finset.mem_toList.1 hp
  · intro h
    exact List.mem_map.2 ⟨_, Finset.mem_toList.2 h, rfl⟩

theorem toEq_mem_toL {A : HardHalf.LinClause n} {p : (Fin n → ZMod 2) × ZMod 2} (h : p ∈ A) :
    toEq p ∈ toL A := List.mem_map.2 ⟨p, Finset.mem_toList.2 h, rfl⟩

theorem length_toL (A : HardHalf.LinClause n) : (toL A).length = A.card := by simp [toL]

theorem toL_empty : toL (∅ : HardHalf.LinClause n) = [] := by simp [toL]

/-- Our clause axioms as Ahmed's clause list. -/
noncomputable def axList (Ax : Set (Clause (Fin n))) : List (ResXor.LinClause n) := by
  classical exact (univ.filter (· ∈ Ax)).toList.map fun C => toL (toLin C)

theorem toL_mem_axList {Ax : Set (Clause (Fin n))} {C : Clause (Fin n)} (hC : C ∈ Ax) :
    toL (toLin C) ∈ axList Ax := by
  simp only [axList, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨C, hC, rfl⟩

theorem mem_axList {Ax : Set (Clause (Fin n))} {C' : ResXor.LinClause n} (h : C' ∈ axList Ax) :
    ∃ C ∈ Ax, C' = toL (toLin C) := by
  classical
  unfold axList at h
  obtain ⟨C, hC, rfl⟩ := List.mem_map.1 (by convert h)
  exact ⟨C, (Finset.mem_filter.1 (Finset.mem_toList.1 hC)).2, rfl⟩

/-- Satisfaction agrees (at Boolean points). -/
theorem lsat_toL_iff (C : Clause (Fin n)) (α : Fin n → Bool) :
    ResXor.LSat (toL (toLin C)) (fun v => bv (α v)) ↔ C.Sat α := by
  constructor
  · rintro ⟨e, he, hev⟩
    obtain ⟨l, hl, hle⟩ := Finset.mem_image.1 (mem_toL.1 he)
    refine ⟨l, hl, bv_inj ?_⟩
    have h1 : e.coef = Pi.single l.1 1 := (congrArg Prod.fst hle).symm
    have h2 : e.rhs = bv l.2 := (congrArg Prod.snd hle).symm
    rw [← h2, ← hev, ResXor.LinEq.eval, h1]
    simp [Pi.single_apply]
  · rintro ⟨l, hl, hle⟩
    refine ⟨toEq (Pi.single l.1 1, bv l.2), toEq_mem_toL (Finset.mem_image.2 ⟨l, hl, rfl⟩), ?_⟩
    simp [ResXor.LinEq.eval, toEq, Pi.single_apply, hle]

theorem falsePoly_toL (C : Clause (Fin n)) (α : Fin n → Bool) :
    ResXor.LinClause.falsePoly (toL (toLin C)) (fun v => bv (α v)) =
      eval (fun v => bval (ZMod 2) (α v)) (clausePoly (ZMod 2) C) := by
  have hb : (fun v => bval (ZMod 2) (α v)) = fun v => bv (α v) := rfl
  by_cases hs : C.Sat α
  · obtain ⟨e, he, hev⟩ := (lsat_toL_iff C α).2 hs
    rw [(eval_clausePoly C α).2 hs]
    unfold ResXor.LinClause.falsePoly
    refine List.prod_eq_zero (List.mem_map.2 ⟨e, he, ?_⟩)
    rw [hev]
    have : ∀ a : ZMod 2, a + a = 0 := by decide
    exact this _
  · rw [ResXor.falsePoly_eq_one_of_not_sat (by rwa [lsat_toL_iff]), eval_clausePoly_one]
    intro l hl hle
    exact hs ⟨l, hl, hle⟩

/-! ## PC: Ahmed's standard PC from `Q(F)` is ours -/

/-- Every standard-PC line from `Q(axList Ax)` is derivable in our PC from the clause
polynomials of `Ax` (same degree), when every clause of `Ax` has width `≤ D`. -/
theorem std_to_pc [NeZero n] {Ax : Set (Clause (Fin n))} {D : ℕ} (hD : 2 ≤ D)
    (hw : ∀ C ∈ Ax, C.card ≤ D) {p : MvPolynomial (Fin n) (ZMod 2)}
    (h : ResXor.StdPCDerivable D (ResXor.QF (axList Ax)) p) :
    PCDerivable (clausePoly (ZMod 2) '' Ax) D p := by
  have h0 : PCDerivable (clausePoly (ZMod 2) '' Ax) D 0 := pc_zero_of_var 0 hD
  induction h with
  | @ax q hq hdeg =>
    rcases hq with ⟨i, rfl⟩ | ⟨-, C', hC', hval⟩
    · exact .bool i hD
    · obtain ⟨C, hC, rfl⟩ := mem_axList hC'
      have hCd : (clausePoly (ZMod 2) C).totalDegree ≤ D :=
        (totalDegree_clausePoly_le C).trans (hw C hC)
      have h1 : PCDerivable (clausePoly (ZMod 2) '' Ax) D (q - clausePoly (ZMod 2) C) := by
        refine bool_complete hD h0 ((totalDegree_sub _ _).trans (max_le hdeg hCd)) fun α => ?_
        rw [map_sub, ← falsePoly_toL]
        have := hval fun v => bv (α v)
        rw [← this]
        simp [bval, bv]
      have := pc_add h1 (.ax ⟨C, hC, rfl⟩ hCd)
      simpa using this
  | lin a b _ _ ih1 ih2 => exact .lin a b ih1 ih2
  | mulX i _ hd ih => exact .mul i ih hd

/-! ## Simulation of `ResLin` (Ahmed's Prop. 5.1, membership form) -/

section Sim

open ResXor

variable {D : ℕ}

/-- Ahmed's `good_lincomb` with the list shapes replaced by membership hypotheses. -/
theorem good_lincomb' (I : PseudoIdeal n D) {K t : ℕ} {φ P P₁ P₂ : Fn n} {e f r : LinEq n}
    {L L₁ L₂ : ResXor.LinClause n}
    (hφ : φ ∈ LowDeg (Fin n) K) (hP : IsApprox L t P) (hP₁ : IsApprox L₁ t P₁)
    (hP₂ : IsApprox L₂ t P₂) (ann : ∀ c ∈ L, φ * gEq c * P ∈ I.carrier)
    (good₁ : φ * P₁ ∈ I.carrier) (good₂ : φ * P₂ ∈ I.carrier) (hrL : r ∈ L)
    (h₁ : ∀ c ∈ L₁, c = e ∨ c ∈ L) (h₂ : ∀ c ∈ L₂, c = f ∨ c ∈ L)
    (hr : gEq e * gEq f * (1 + gEq r) = 0) (hbud : K + 2 * t + 4 ≤ D) : φ * P ∈ I.carrier := by
  have hg1 : ∀ c : LinEq n, 1 + gEq c ∈ LowDeg (Fin n) 1 :=
    fun c => add_mem (one_mem_lowDeg 1) (gEq_mem_lowDeg c)
  rw [fn_split (φ * P) (gEq r)]
  refine add_mem ?_ ?_
  · have hA := fn_add_self (φ * P * (1 + gEq r) * gEq e)
    have hB := fn_add_self (φ * P * (1 + gEq r) * gEq e * gEq f)
    have hsplit : φ * P * (1 + gEq r) = φ * P * ((1 + gEq r) * (1 + gEq e)) +
        φ * P * ((1 + gEq r) * gEq e * (1 + gEq f)) + φ * P * (gEq e * gEq f * (1 + gEq r)) := by
      linear_combination -hA - hB
    rw [hsplit, hr, mul_zero, add_zero]
    refine add_mem ?_ ?_
    · refine transfer I (s := 2) hφ hP hP₁ (lowDeg_mono (by norm_num) (lowDeg_mul (hg1 r) (hg1 e)))
        ann good₁ ?_ (by omega)
      intro c hc
      rcases h₁ c hc with rfl | hc
      · rw [show (1 + gEq r) * (1 + gEq c) * gEq c = (1 + gEq r) * (gEq c * (1 + gEq c)) by ring,
          fn_mul_one_add_self, mul_zero]
        exact zero_mem _
      · exact gEq_mul_mem_gIdeal hc (lowDeg_mono (by norm_num) (lowDeg_mul (hg1 r) (hg1 e)))
    · refine transfer I (s := 3) hφ hP hP₂
        (lowDeg_mono (by norm_num) (lowDeg_mul (lowDeg_mul (hg1 r) (gEq_mem_lowDeg e)) (hg1 f)))
        ann good₂ ?_ (by omega)
      intro c hc
      rcases h₂ c hc with rfl | hc
      · rw [show (1 + gEq r) * gEq e * (1 + gEq c) * gEq c =
            (1 + gEq r) * gEq e * (gEq c * (1 + gEq c)) by ring, fn_mul_one_add_self, mul_zero]
        exact zero_mem _
      · exact gEq_mul_mem_gIdeal hc
          (lowDeg_mono (by norm_num) (lowDeg_mul (lowDeg_mul (hg1 r) (gEq_mem_lowDeg e)) (hg1 f)))
  · rw [show φ * P * gEq r = φ * gEq r * P by ring]
    exact ann r hrL

/-- **Pang's simulation on `ResLin`.** Given Ahmed's common annihilator `φ` and approximators
`P (toL A)` for the lines `A ∈ lf`, every line of a `ResLin` derivation inside `lf` satisfies
`φ · P (toL A) ∈ I`. -/
theorem resLin_simulate (I : PseudoIdeal n D) {K t w : ℕ} {Ax : Set (Clause (Fin n))}
    {lf : List (HardHalf.LinClause n)} {φ : Fn n} {P : ResXor.LinClause n → Fn n}
    (hφ : φ ∈ LowDeg (Fin n) K) (hP : ∀ A ∈ lf, IsApprox (toL A) t (P (toL A)))
    (ann : ∀ A ∈ lf, ∀ e ∈ toL A, φ * gEq e * P (toL A) ∈ I.carrier)
    (hax : ∀ C ∈ Ax, LinClause.falsePoly (toL (toLin C)) ∈ I.carrier)
    (hw : ∀ C ∈ Ax, C.card ≤ w) (hbud : K + 2 * t + 4 ≤ D) (hbudw : K + t + w + 1 ≤ D) :
    ∀ l, ResLin Ax l → (∀ A ∈ l, A ∈ lf) → ∀ A ∈ l, φ * P (toL A) ∈ I.carrier := by
  have step : ∀ {l : List (HardHalf.LinClause n)} {new : HardHalf.LinClause n},
      ((∀ A ∈ l, A ∈ lf) → ∀ A ∈ l, φ * P (toL A) ∈ I.carrier) →
      ((∀ A ∈ new :: l, A ∈ lf) → (∀ A ∈ l, φ * P (toL A) ∈ I.carrier) →
        φ * P (toL new) ∈ I.carrier) →
      (∀ A ∈ new :: l, A ∈ lf) → ∀ A ∈ new :: l, φ * P (toL A) ∈ I.carrier := by
    intro l new ih hnew hsub A hA
    have ih' := ih fun B hB => hsub B (List.mem_cons_of_mem _ hB)
    rcases List.mem_cons.1 hA with rfl | hA
    · exact hnew hsub ih'
    · exact ih' A hA
  have inN : ∀ {l : List (HardHalf.LinClause n)} {new : HardHalf.LinClause n},
      (∀ A ∈ new :: l, A ∈ lf) → new ∈ lf := fun hsub => hsub _ List.mem_cons_self
  have inL : ∀ {l : List (HardHalf.LinClause n)} {new A : HardHalf.LinClause n},
      (∀ A ∈ new :: l, A ∈ lf) → A ∈ l → A ∈ lf :=
    fun hsub hA => hsub _ (List.mem_cons_of_mem _ hA)
  intro l h
  induction h with
  | nil => intro _ A hA; simp at hA
  | @ax l C _ hC ih =>
    refine step ih fun hsub _ => ?_
    exact good_axiom I hφ (hP _ (inN hsub)) (ann _ (inN hsub)) (hax C hC)
      (by rw [length_toL]; exact card_image_le.trans (hw C hC)) hbudw
  | @bool l i _ ih =>
    refine step ih fun hsub _ => ?_
    refine good_of_one_mem I hφ (hP _ (inN hsub)) (ann _ (inN hsub)) ?_ (by omega)
    rw [← gEq_bool_sum i, show gEq (⟨Pi.single i 1, 0⟩ : LinEq n) + gEq ⟨Pi.single i 1, 1⟩ =
      1 * gEq (⟨Pi.single i 1, 0⟩ : LinEq n) + 1 * gEq ⟨Pi.single i 1, 1⟩ by ring]
    exact add_mem (gEq_mul_mem_gIdeal (mem_toL.2 (by simp)) (one_mem_lowDeg 0))
      (gEq_mul_mem_gIdeal (mem_toL.2 (by simp)) (one_mem_lowDeg 0))
  | @zero l _ ih =>
    refine step ih fun hsub _ => ?_
    refine good_of_one_mem I hφ (hP _ (inN hsub)) (ann _ (inN hsub)) ?_ (by omega)
    rw [← gEq_zero_zero (n := n), ← one_mul (gEq (⟨0, 0⟩ : LinEq n))]
    exact gEq_mul_mem_gIdeal (mem_toL.2 (by simp)) (one_mem_lowDeg 0)
  | @lin l A B f g a b _ h1 h2 ih =>
    refine step ih fun hsub ih' => ?_
    refine good_lincomb' I (e := toEq (f, a)) (f := toEq (g, b)) (r := toEq (f + g, a + b)) hφ
      (hP _ (inN hsub)) (hP _ (inL hsub h1)) (hP _ (inL hsub h2)) (ann _ (inN hsub))
      (ih' _ h1) (ih' _ h2) (toEq_mem_toL (mem_insert_self _ _)) ?_ ?_ ?_ hbud
    · intro c hc
      rcases mem_insert.1 (mem_toL.1 hc) with he | he
      · exact Or.inl (by cases c; simp_all [toEq])
      · exact Or.inr (mem_toL.2 (mem_insert_of_mem (mem_union_left _ he)))
    · intro c hc
      rcases mem_insert.1 (mem_toL.1 hc) with he | he
      · exact Or.inl (by cases c; simp_all [toEq])
      · exact Or.inr (mem_toL.2 (mem_insert_of_mem (mem_union_right _ he)))
    · have := gEq_lincomb 1 1 (toEq (f, a)) (toEq (g, b))
      have e : eqLC 1 1 (toEq (f, a)) (toEq (g, b)) = toEq (f + g, a + b) := by
        simp [eqLC, toEq]
      rwa [e] at this
  | @weak l A B _ hA hAB ih =>
    refine step ih fun hsub ih' => ?_
    exact good_of_sub I hφ (hP _ (inN hsub)) (hP _ (inL hsub hA)) (ann _ (inN hsub)) (ih' _ hA)
      (fun e he => Or.inl (mem_toL.2 (hAB (mem_toL.1 he)))) (by omega)
  | @del l A _ hA ih =>
    refine step ih fun hsub ih' => ?_
    refine good_of_sub I hφ (hP _ (inN hsub)) (hP _ (inL hsub hA)) (ann _ (inN hsub)) (ih' _ hA)
      (fun e he => ?_) (by omega)
    rcases mem_insert.1 (mem_toL.1 he) with h0 | h0
    · have h1 : e.rhs = 1 := congrArg Prod.snd h0
      refine Or.inr (gEq_false (congrArg Prod.fst h0) ?_)
      rw [h1]; exact one_ne_zero
    · exact Or.inl (mem_toL.2 h0)

end Sim

/-! ## The theorem -/

/-- **Pang's degree–size relation for Res(⊕) (Thm 1.1, `p = 2`, `r = 1`) holds**, via Ahmed's
machine-checked proof: `PangDegreeSize` is now a theorem. -/
theorem pangDegreeSize_holds : PangDegreeSize := by
  intro n Ax w D hw hD hPC l hl hbot
  have hlen : (1 : ℝ) ≤ l.length := by
    have : 0 < l.length := List.length_pos_of_mem hbot
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0; simp [hlen]
  have : NeZero n := ⟨by omega⟩
  have hD32 : 32 ≤ D := le_of_max_le_left hD
  have hwD : 8 * w ≤ D := le_of_max_le_right hD
  have hD2 : 2 ≤ D := by omega
  -- unsatisfiability, from soundness of `ResLin`
  have hunsat : ∀ α : Fin n → Bool, ∃ C ∈ Ax, ¬ C.Sat α := by
    intro α
    by_contra hall
    push Not at hall
    obtain ⟨p, hp, -⟩ := resLin_sound hall hl ∅ hbot
    simp at hp
  -- Ahmed's PC side
  set F := axList Ax with hF
  have hstd : ¬ ResXor.StdPCDerivable D (ResXor.QF F) 1 := fun h =>
    hPC (std_to_pc hD2 (fun C hC => (hw C hC).trans (by omega)) h)
  obtain ⟨I, hI1, hIax⟩ := ResXor.exists_pseudoIdeal hD2 hstd
  have hwF : ∀ C' ∈ F, C'.length ≤ w := by
    intro C' hC'
    obtain ⟨C, hC, rfl⟩ := mem_axList hC'
    rw [length_toL]; exact card_image_le.trans (hw C hC)
  have haxF : ∀ C' ∈ F, ResXor.LinClause.falsePoly C' ∈ I.carrier :=
    fun C' hC' => hIax C' hC' ((hwF C' hC').trans (by omega))
  have hax : ∀ C ∈ Ax, ResXor.LinClause.falsePoly (toL (toLin C)) ∈ I.carrier :=
    fun C hC => haxF _ (toL_mem_axList hC)
  have hunsatF : ∀ x : Fin n → ZMod 2, ∃ C' ∈ F, ¬ ResXor.LSat C' x := by
    intro x
    obtain ⟨C, hC, hns⟩ := hunsat fun v => ofZ (x v)
    refine ⟨_, toL_mem_axList hC, fun hs => hns ((lsat_toL_iff C _).1 ?_)⟩
    simpa using hs
  have hDn : D < n + w := by
    by_contra hge
    exact hI1 (ResXor.one_mem_of_unsat I haxF hwF (by omega) hunsatF)
  set K := D / 4 with hK
  set t := D / 8 with ht
  have hK1 : 1 ≤ K := by omega
  have hKn : K ≤ n + 1 := by omega
  by_contra hlt
  push Not at hlt
  have hkey : (D : ℝ) ^ 2 / (2048 * n) ≤ ResXor.eta n K * t :=
    (ResXor.param_bound n D hn hD32).trans
      (mul_le_mul_of_nonneg_right (ResXor.eta_ge n K hK1 hKn) (Nat.cast_nonneg _))
  have hη0 := ResXor.one_sub_eta_nonneg n K
  have hpow : (1 - ResXor.eta n K) ^ t ≤ Real.exp (-(ResXor.eta n K * t)) := by
    calc (1 - ResXor.eta n K) ^ t ≤ Real.exp (-ResXor.eta n K) ^ t := by
          apply pow_le_pow_left₀ hη0
          linarith [Real.add_one_le_exp (-ResXor.eta n K)]
      _ = Real.exp (-(ResXor.eta n K * t)) := by
          rw [← Real.exp_nat_mul]; ring_nf
  have hS : ((l.map toL).length : ℝ) * (1 - ResXor.eta n K) ^ t < 1 := by
    rw [List.length_map]
    have hexp : Real.exp ((D : ℝ) ^ 2 / (2048 * n)) * Real.exp (-(ResXor.eta n K * t)) ≤ 1 := by
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by linarith)
    calc (l.length : ℝ) * (1 - ResXor.eta n K) ^ t
        ≤ l.length * Real.exp (-(ResXor.eta n K * t)) :=
          mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
      _ < Real.exp ((D : ℝ) ^ 2 / (2048 * n)) * Real.exp (-(ResXor.eta n K * t)) :=
          mul_lt_mul_of_pos_right hlt (Real.exp_pos _)
      _ ≤ 1 := hexp
  obtain ⟨φ, hφ, hφI, Pf, hPf, ann⟩ :=
    ResXor.common_annihilator I hI1 (l.map toL) hK1 (by omega : K + t + 2 ≤ D) hS
  have h := resLin_simulate I hφ (fun A hA => hPf _ (List.mem_map_of_mem hA))
    (fun A hA => ann _ (List.mem_map_of_mem hA)) hax hw (by omega : K + 2 * t + 4 ≤ D)
    (by omega : K + t + w + 1 ≤ D) l hl (fun A hA => hA) ∅ hbot
  have h1 := hPf _ (List.mem_map_of_mem hbot)
  rw [toL_empty] at h h1
  rw [h1.eq_one_of_nil, mul_one] at h
  exact hφI h

open Classical in
/-- **Unconditional** Res(⊕) lower bound on random wirings: all but a `(128K⁴ + 144MΛ)/n`
fraction of the wirings have, for every 3-forcing `P` (e.g. `maj5`) and every `y`, every
Res(⊕) refutation of the canonical CNF of size `≥ exp(⌊n/(72MΛ)⌋²/(2048n))`. -/
theorem resLin_hardness_random_unconditional {m : ℕ} {Δ : ℝ} (hΔ : 1 ≤ Δ)
    (hm : (m : ℝ) ≤ Δ * n) (hn : 2880 * Mc Δ * Lc Δ ≤ n) :
    ((univ.filter fun S : Wiring n m => ¬ ∀ P, Forcing3 P →
        HardCertResLin P S (((n / (72 * Mc Δ * Lc Δ) : ℕ) : ℝ) ^ 2 / (2048 * n))).card : ℝ) ≤
      (128 * Kc Δ ^ 4 + 144 * Mc Δ * Lc Δ) / n * Fintype.card (Wiring n m) :=
  resLin_hardness_random pangDegreeSize_holds hΔ hm hn

end PCLower

namespace MajXor

open Finset HardHalf PCLower OrderNecessity OrderNecessity.NativeGold

variable {n m : ℕ}

/-- **Unconditional** Res(⊕) bound on a fixed expanding 15-wiring for the MAJ5∘XOR₃ learner. -/
theorem resLin_ext_expanding_unconditional (S : W15 n m) (y : Fin m → Bool)
    {s d₀ D₀ : ℕ} (hd₀ : 1 ≤ d₀) (hs : 16380 * d₀ ≤ s)
    (hexp : ∀ T : Finset (Fin m), T.card ≤ s → (55 / 4 : ℝ) * T.card ≤ (nbhdK S T).card)
    (hdeg : ∀ v, (univ.filter fun q : Fin m × Fin 15 => S q.1 q.2 = v).card ≤ d₀)
    (hD₀ : 40 ≤ D₀) (hD₀s : (D₀ : ℝ) ≤ s / (1092 * d₀))
    {l : List (LinClause (n + m * 5))} (hl : ResLin (extCNF 3 S y) l)
    (hbot : (∅ : LinClause (n + m * 5)) ∈ l) :
    Real.exp ((D₀ : ℝ) ^ 2 / (2048 * (n + m * 5 : ℕ))) ≤ l.length :=
  resLin_ext_expanding pangDegreeSize_holds S y hd₀ hs hexp hdeg hD₀ hD₀s hl hbot

open Classical in
/-- **Unconditional** Res(⊕) bound for the MAJ5∘XOR₃ learner on uniform random wirings: with
`m ≤ Δn`, `Δ ≥ 1`, `n ≥ 43680MΛ`, all but a `(448K⁴ + 2184MΛ)/n` fraction of the 15-wirings have,
for every `y`, every Res(⊕) refutation of the extended CNF of size
`≥ exp(⌊n/(1092MΛ)⌋² / (2048(n+5m)))`, i.e. `exp(Ω(n))` for `m = O(n)`. -/
theorem resLin_ext_random_unconditional {Δ : ℝ} (hΔ : 1 ≤ Δ) (hm : (m : ℝ) ≤ Δ * n)
    (hn : 43680 * M15 Δ * L15 Δ ≤ n) :
    ((univ.filter fun S : W15 n m => ¬ ∀ (y : Fin m → Bool) (l : List (LinClause (n + m * 5))),
        ResLin (extCNF 3 S y) l → (∅ : LinClause (n + m * 5)) ∈ l →
          Real.exp (((n / (1092 * M15 Δ * L15 Δ) : ℕ) : ℝ) ^ 2 / (2048 * (n + m * 5 : ℕ))) ≤
            l.length).card : ℝ) ≤
      (448 * K15 Δ ^ 4 + 2184 * M15 Δ * L15 Δ) / n * Fintype.card (W15 n m) :=
  resLin_ext_random pangDegreeSize_holds hΔ hm hn

end MajXor
