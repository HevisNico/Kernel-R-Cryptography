import BraunGlue
import LemmaGScaffold

/-! # From `ResLin` to Braun's `AffineDAG`, and the frame-local clause axioms

* `litMap p`: the affine map `x ↦ ⟨p.1, x⟩ + p.2 + 1`, which is `1` exactly when the linear
  literal `p` (`lin p.1 x = p.2`) holds. `linCl D` is the linear clause `D` as Braun's
  `FiniteParityClause`; `linCl_holds`: same semantics.
* **`resLin_affineDAG`** (L2): a `ResLin` refutation with `S` lines gives an `AffineDAG` with `S`
  lines whose initial clauses are the axioms (as `linCl ∘ toLin`) or tautologies, ending in `∅`.
* **`canon_hAx`** (L1): the clause polynomials `clauseFalsityPolynomial (linCl (toLin C))` of the
  canonical CNF clauses are frame-local axioms of Lemma G's frame `gFrame` (they use only the
  variables of one constraint and vanish on its solutions).
-/

set_option linter.unusedSectionVars false

namespace PCLower

open Finset MvPolynomial HardHalf MathResearch.PolynomialCalculus

variable {n : ℕ}

/-! ## Linear literals as affine maps -/

/-- The affine map of the linear literal `lin p.1 x = p.2`: `x ↦ ∑ p.1 v x v + p.2 + 1`. -/
noncomputable def litMap (p : (Fin n → ZMod 2) × ZMod 2) : (Fin n → ZMod 2) →ᵃ[ZMod 2] ZMod 2 :=
  (∑ v, p.1 v • (LinearMap.proj v : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2)).toAffineMap +
    AffineMap.const (ZMod 2) (Fin n → ZMod 2) (p.2 + 1)

theorem litMap_apply (p : (Fin n → ZMod 2) × ZMod 2) (x : Fin n → ZMod 2) :
    litMap p x = ∑ v, p.1 v * x v + (p.2 + 1) := by
  simp [litMap]

theorem litMap_linear (p : (Fin n → ZMod 2) × ZMod 2) (y : Fin n → ZMod 2) :
    (litMap p).linear y = ∑ v, p.1 v * y v := by
  simp [litMap, LinearMap.sum_apply]

/-- A linear clause as one of Braun's parity clauses. -/
noncomputable def linCl (D : LinClause n) : FiniteParityClause (Fin n) := by
  classical exact D.image litMap

theorem eq_one_iff_zmod2 (a b : ZMod 2) : a + (b + 1) = 1 ↔ a = b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide

/-- The parity clause `linCl D` holds at `x` iff `D` holds at the Boolean point `ofZ ∘ x`. -/
theorem linCl_holds (D : LinClause n) (x : Fin n → ZMod 2) :
    MathResearch.clauseHolds (linCl D) x ↔ D.Sat (fun v => ofZ (x v)) := by
  classical
  have hlin : ∀ c : Fin n → ZMod 2, lin c (fun v => ofZ (x v)) = ∑ v, c v * x v := by
    intro c; simp [lin]
  constructor
  · rintro ⟨g, hg, hgx⟩
    simp only [linCl, mem_image] at hg
    obtain ⟨p, hp, rfl⟩ := hg
    refine ⟨p, hp, ?_⟩
    rw [hlin, ← eq_one_iff_zmod2, ← litMap_apply]; exact hgx
  · rintro ⟨p, hp, he⟩
    refine ⟨litMap p, by simp only [linCl]; exact mem_image_of_mem _ hp, ?_⟩
    rw [litMap_apply, eq_one_iff_zmod2, ← hlin]; exact he

theorem linCl_empty : linCl (∅ : LinClause n) = ∅ := by
  classical simp [linCl]

/-! ## L2: `ResLin` refutations as `AffineDAG`s -/

/-- Derivations in which every line is an axiom, a tautology, or semantically implied by two
earlier lines (newest line first). -/
inductive SemDer (Ax : Set (Clause (Fin n))) : List (LinClause n) → Prop
  | nil : SemDer Ax []
  | cons {L D} : SemDer Ax L →
      ((∃ C ∈ Ax, D = toLin C) ∨ (∀ x, D.Sat x) ∨
        ∃ A ∈ L, ∃ B ∈ L, ∀ x, A.Sat x → B.Sat x → D.Sat x) → SemDer Ax (D :: L)

theorem semDer_of_resLin {Ax : Set (Clause (Fin n))} {l : List (LinClause n)}
    (h : ResLin Ax l) : SemDer Ax l := by
  induction h with
  | nil => exact .nil
  | ax _ hC ih => exact .cons ih (Or.inl ⟨_, hC, rfl⟩)
  | bool i _ ih =>
    refine .cons ih (Or.inr (Or.inl fun x => ?_))
    cases hxi : x i
    · exact ⟨_, mem_insert_self _ _, by simp [lin_single, hxi]⟩
    · exact ⟨_, mem_insert_of_mem (mem_singleton_self _), by simp [lin_single, hxi]⟩
  | zero _ ih => exact .cons ih (Or.inr (Or.inl fun x => ⟨_, mem_singleton_self _, lin_zero x⟩))
  | @lin l A B f g a b _ h1 h2 ih =>
    refine .cons ih (Or.inr (Or.inr ⟨_, h1, _, h2, fun x hp hq => ?_⟩))
    obtain ⟨p, hp, hpx⟩ := hp
    obtain ⟨q, hq, hqx⟩ := hq
    rcases mem_insert.1 hp with rfl | hp
    · rcases mem_insert.1 hq with rfl | hq
      · exact ⟨_, mem_insert_self _ _, by rw [lin_add, hpx, hqx]⟩
      · exact ⟨q, mem_insert_of_mem (mem_union_right _ hq), hqx⟩
    · exact ⟨p, mem_insert_of_mem (mem_union_left _ hp), hpx⟩
  | weak _ hA hAB ih =>
    refine .cons ih (Or.inr (Or.inr ⟨_, hA, _, hA, fun x hp _ => ?_⟩))
    obtain ⟨p, hp, hpx⟩ := hp
    exact ⟨p, hAB hp, hpx⟩
  | del _ hA ih =>
    refine .cons ih (Or.inr (Or.inr ⟨_, hA, _, hA, fun x hp _ => ?_⟩))
    obtain ⟨p, hp, hpx⟩ := hp
    rcases mem_insert.1 hp with rfl | hp
    · simp [lin_zero] at hpx
    · exact ⟨p, hp, hpx⟩

/-- The initial clauses of the translated DAG: axioms and tautologies. -/
def dagInit (Ax : Set (Clause (Fin n))) : Set (FiniteParityClause (Fin n)) :=
  {E | (∃ C ∈ Ax, E = linCl (toLin C)) ∨ ∀ x, MathResearch.clauseHolds E x}

/-- The index form of `SemDer`, oldest line first. -/
theorem semDer_index {Ax : Set (Clause (Fin n))} {l : List (LinClause n)} (h : SemDer Ax l) :
    ∀ i (hi : i < l.reverse.length), linCl (l.reverse[i]) ∈ dagInit Ax ∨
      ∃ a < i, ∃ b < i, ∀ (ha : a < l.reverse.length) (hb : b < l.reverse.length) x,
        MathResearch.clauseHolds (linCl l.reverse[a]) x →
        MathResearch.clauseHolds (linCl l.reverse[b]) x →
        MathResearch.clauseHolds (linCl l.reverse[i]) x := by
  induction h with
  | nil => intro i hi; simp at hi
  | @cons L D _ hD ih =>
    intro i hi
    simp only [List.reverse_cons, List.length_append, List.length_reverse, List.length_singleton]
      at hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · -- an old line
      have hi' : i < L.reverse.length := by simpa using hi
      rcases ih i hi' with h1 | ⟨a, hai, b, hbi, hab⟩
      · left; simpa [List.reverse_cons, List.getElem_append_left hi'] using h1
      · right
        refine ⟨a, hai, b, hbi, fun ha hb x hxa hxb => ?_⟩
        have ha' : a < L.reverse.length := by omega
        have hb' : b < L.reverse.length := by omega
        simp only [List.reverse_cons, List.getElem_append_left hi', List.getElem_append_left ha',
          List.getElem_append_left hb'] at hxa hxb ⊢
        exact hab ha' hb' x hxa hxb
    · -- the new line `D`
      have hlast : (D :: L).reverse[L.length]'(by simp) = D := by
        simp [List.reverse_cons]
      rw [hlast]
      rcases hD with ⟨C, hC, rfl⟩ | htaut | ⟨A, hA, B, hB, hAB⟩
      · exact Or.inl (Or.inl ⟨C, hC, rfl⟩)
      · refine Or.inl (Or.inr fun x => ?_)
        rw [linCl_holds]; exact htaut _
      · right
        obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem (List.mem_reverse.2 hA)
        obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem (List.mem_reverse.2 hB)
        have ha' : a < L.length := by simpa using ha
        have hb' : b < L.length := by simpa using hb
        refine ⟨a, ha', b, hb', fun ha2 hb2 x hxa hxb => ?_⟩
        simp only [List.reverse_cons, List.getElem_append_left ha,
          List.getElem_append_left hb] at hxa hxb
        rw [linCl_holds] at hxa hxb ⊢
        exact hAB _ hxa hxb

/-- **L2.** A `ResLin` refutation with `l.length` lines is an `AffineDAG` (Braun's semantic
rules) with `l.length` lines from `dagInit Ax`, one of which is empty. -/
theorem resLin_affineDAG {Ax : Set (Clause (Fin n))} {l : List (LinClause n)} (h : ResLin Ax l)
    (hbot : (∅ : LinClause n) ∈ l) :
    ∃ C : Fin l.length → FiniteParityClause (Fin n), Nonempty (AffineDAG (dagInit Ax) C) ∧
      ∃ finish, C finish = ∅ := by
  have hidx := semDer_index (semDer_of_resLin h)
  have hlen : l.reverse.length = l.length := List.length_reverse
  refine ⟨fun i => linCl (l.reverse[i.1]'(by rw [hlen]; exact i.2)), ?_, ?_⟩
  · refine ⟨⟨fun i => ?_⟩⟩
    have hi : i.1 < l.reverse.length := by rw [hlen]; exact i.2
    by_cases hI : linCl (l.reverse[i.1]) ∈ dagInit Ax
    · exact .initial hI
    · have hex := (hidx i.1 hi).resolve_left hI
      have ha := Classical.choose_spec hex
      have hb := Classical.choose_spec ha.2
      exact .binary ⟨Classical.choose hex, by omega⟩ ⟨Classical.choose ha.2, by omega⟩
        ha.1 hb.1 (fun x hxa hxb => hb.2 _ _ x hxa hxb)
  · obtain ⟨i, hi, he⟩ := List.getElem_of_mem (List.mem_reverse.2 hbot)
    refine ⟨⟨i, by rw [← hlen]; exact hi⟩, ?_⟩
    simp only [he, linCl_empty]

/-! ## L1: the clause axioms of the canonical CNF are frame-local -/

theorem ofZ_bval (b : Bool) : ofZ (bval (ZMod 2) b) = b := by
  cases b <;> decide

theorem mem_vars_smul_X {c : ZMod 2} {i u : Fin n}
    (h : u ∈ (c • X i : MvPolynomial (Fin n) (ZMod 2)).vars) : u = i ∧ c ≠ 0 := by
  rcases zmod2_cases c with rfl | rfl
  · rw [zero_smul, vars_0] at h; exact absurd h (Finset.notMem_empty _)
  · rw [one_smul, vars_X] at h; exact ⟨mem_singleton.1 h, one_ne_zero⟩

/-- The variables of the polynomial of an affine map lie in its linear support. -/
theorem vars_finiteAffinePolynomial (g : (Fin n → ZMod 2) →ᵃ[ZMod 2] ZMod 2) (v : Fin n)
    (hg : ∀ i, i ≠ v → g.linear (Pi.single i 1) = 0) :
    (MathResearch.finiteAffinePolynomial g).vars ⊆ {v} := by
  classical
  intro u hu
  simp only [MathResearch.finiteAffinePolynomial, LinearMap.coe_mk, AddHom.coe_mk] at hu
  have h1 := vars_add_subset _ _ hu
  rw [vars_C, Finset.empty_union] at h1
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (vars_sum_subset _ _ h1)
  obtain ⟨rfl, hc⟩ := mem_vars_smul_X hi
  by_cases hiv : u = v
  · exact mem_singleton.2 hiv
  · exfalso; apply hc
    convert hg u hiv using 2
    funext j
    by_cases h : u = j
    · subst h; simp
    · simp [h, Ne.symm h]

/-- The literal `x v = b` has polynomial in the variable `v` only. -/
theorem vars_litMap_single (v : Fin n) (c : ZMod 2) :
    (MathResearch.finiteAffinePolynomial (litMap (Pi.single v 1, c))).vars ⊆ {v} := by
  refine vars_finiteAffinePolynomial _ v fun i hi => ?_
  rw [litMap_linear]
  simp [Pi.single_apply, hi]

variable {m : ℕ}

/-- The clause of `canonCNFk` for constraint `j` and forbidden pattern `z`. -/
def canonClause {k : ℕ} (S : WiringK k n m) (j : Fin m) (z : Fin k → Bool) : Clause (Fin n) :=
  univ.image fun p => (S j p, !z p)

/-- The index type of the canonical CNF: pairs `(j, z)` with `P z ≠ y j`. -/
abbrev CanonIdx {k : ℕ} (P : (Fin k → Bool) → Bool) (y : Fin m → Bool) :=
  {q : Fin m × (Fin k → Bool) // P q.2 ≠ y q.1}

/-- The canonical clauses as Braun's parity clauses. -/
noncomputable def canonA {k : ℕ} (P : (Fin k → Bool) → Bool) (S : WiringK k n m)
    (y : Fin m → Bool) (q : CanonIdx P y) : FiniteParityClause (Fin n) :=
  linCl (toLin (canonClause S q.1.1 q.1.2))

theorem canonA_card {k : ℕ} (P : (Fin k → Bool) → Bool) (S : WiringK k n m) (y : Fin m → Bool)
    (q : CanonIdx P y) : (canonA P S y q).card ≤ k := by
  classical
  simp only [canonA, linCl, toLin, canonClause]
  refine card_image_le.trans (card_image_le.trans (card_image_le.trans ?_))
  simp

/-- **L1.** The clause polynomials of the canonical clauses are frame-local axioms of
Lemma G's frame. -/
theorem canon_hAx {k : ℕ} (P : (Fin k → Bool) → Bool) (S : WiringK k n m) (y : Fin m → Bool) :
    ∀ f ∈ Set.range (fun q => clauseFalsityPolynomial (canonA P S y q)), ∃ j,
      f.vars ⊆ (gFrame P S y).vars j ∧
      ∀ α, (gFrame P S y).con j α → MvPolynomial.eval (fun v => bval (ZMod 2) (α v)) f = 0 := by
  classical
  rintro _ ⟨⟨⟨j, z⟩, hz⟩, rfl⟩
  refine ⟨j, ?_, fun α hα => ?_⟩
  · simp only [clauseFalsityPolynomial]
    refine (vars_prod _).trans fun u hu => ?_
    obtain ⟨g, hg, hu⟩ := mem_biUnion.1 hu
    have hu' : u ∈ (MathResearch.finiteAffinePolynomial g).vars := by
      have := vars_sub_subset (p := (1 : MvPolynomial (Fin n) (ZMod 2)))
        (q := MathResearch.finiteAffinePolynomial g) hu
      rwa [vars_one, Finset.empty_union] at this
    simp only [canonA, linCl, toLin, canonClause, mem_image] at hg
    obtain ⟨_, ⟨⟨_, ⟨p, -, rfl⟩, rfl⟩, rfl⟩⟩ := hg
    have := vars_litMap_single (S j p) _ hu'
    rw [mem_singleton.1 this]
    exact mem_image_of_mem _ (mem_univ p)
  · rw [clauseFalsityPolynomial_eval_eq_zero_iff, canonA, linCl_holds]
    simp only [ofZ_bval]
    rw [toLin_sat]
    have hne : (fun p => α (S j p)) ≠ z := fun e => hz (e ▸ hα)
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hne
    refine ⟨(S j p, !z p), mem_image.2 ⟨p, mem_univ _, rfl⟩, ?_⟩
    simp only
    cases h : α (S j p) <;> cases h' : z p <;> simp_all

/-! ## The composed bound for the canonical CNF -/

/-- **Braun's criterion for the canonical CNF.** On a wiring with Lemma G expansion
(`|N(T)| ≥ (4 − 1/4)|T|` for `|T| ≤ s`) and the MN occurrence conditions at degree
`B = k(max(2h+5, 4h+1)+1)`, every family `Good` of variable sets of size `≤ k` with empty MN
support bounds every Res(⊕) refutation of the canonical CNF:
`#Good ≤ (3·size + #clauses)·C(n − (h(k+1)+1) + k, k)`. -/
theorem resLin_good_bound {P : (Fin 5 → Bool) → Bool} (hP : Stifled2 5 P) (S : WiringK 5 n m)
    (y : Fin m → Bool) [Nonempty (CanonIdx P y)] [Nonempty (Fin n)] {s : ℕ} (hs : 2 ≤ s)
    (hexp : ∀ T : Finset (Fin m), T.card ≤ s →
      ((5 : ℕ) - 1 - 1 / 4 : ℝ) * T.card ≤ (nbhdK S T).card)
    (h k : ℕ) (hh : 1 ≤ h) (hk : 1 ≤ k)
    (hD : ∀ X : Finset (Fin n), X.card ≤ k * (max (2 * h + 5) (4 * h + 1) + 1) →
      2 * (((gFrame P S y).nb X).card : ℝ) ≤ (1 - 2 * (1 / 4)) / 3 * s)
    (hvars : ∀ j, 2 * (((gFrame P S y).nb ((gFrame P S y).vars j)).card : ℝ) ≤
      (1 - 2 * (1 / 4)) / 3 * s)
    (Good : Finset (Finset (Fin n))) (hGk : ∀ t ∈ Good, t.card ≤ k)
    (hGs : ∀ t ∈ Good, (gFrame P S y).Sup s t = ∅)
    {l : List (LinClause n)} (hl : ResLin (canonCNFk P S y) l) (hbot : (∅ : LinClause n) ∈ l) :
    Good.card ≤ (3 * l.length + Fintype.card (CanonIdx P y)) *
      (n - (h * (k + 1) + 1) + k).choose k := by
  obtain ⟨C, ⟨dag⟩, finish, hfin⟩ := resLin_affineDAG hl hbot
  have key := braun_mn_bound (gFrame P S y) (δ := (1 - 2 * (1 / 4)) / 3) (by norm_num) hs
    (fun T hT => bd_card_ge P S y (by norm_num) hP T (hexp T hT)) h k 5 hh hk hD hvars
    _ (canon_hAx P S y) (dagInit (canonCNFk P S y)) C dag finish hfin (canonA P S y)
    (canonA_card P S y) ?_ (fun q => ⟨q, rfl⟩) Good hGk hGs
  · simpa using key
  · rintro D (⟨Cl, ⟨j, z, hz, rfl⟩, rfl⟩ | htaut)
    · exact ⟨⟨(j, z), hz⟩, fun x hx => hx⟩
    · exact ⟨Classical.arbitrary _, fun x _ => htaut x⟩

end PCLower
