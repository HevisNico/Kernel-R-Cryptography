import PangBridge
import ReceiptFree

/-! # Presence is exponentially hard to certify in Res(⊕): the indicator-gadget curriculum

Fix a predicate `P : (Fin k → Bool) → Bool`, a wiring `S` of `m` injective `k`-scopes on `n`
variables and a target `y`. The **indicator-gadget curriculum** `E(S, y)` has ports
`Port k n m = Fin n ⊕ (Fin m ⊕ (Fin m × Fin k × Bool))` (`u_v`, `q_j`, `(j, i, b)`) and lessons
`Les n P y = (Fin n × Bool) ⊕ {(j, z) // P z = y j}`:

* the variable lesson `(v, c)` is `{u_v} ∪ {(j, i, c) : S j i = v}` (`c = false`: `A_v`,
  `c = true`: `B_v`);
* the constraint lesson `(j, z)` is `{q_j} ∪ {(j, i, z i) : i}`.

`gCNF P S y` is the exact-cover CNF of `E(S, y)` (`ecCNF`): one variable per lesson (indexed by
`Fin (gN n P y)` through `Fintype.equivFin`), and for each port `p` the clause `⋁_{L ∋ p} s_L`
and, for each pair of distinct lessons through `p`, the clause `¬s_L ∨ ¬s_L'`.

Main results.
1. **`gadget_to_canon`** (transfer): over any field, a degree-`D` PC refutation of `gCNF P S y`
   gives a degree-`k · max(D, 2)` PC refutation of the canonical CNF of `P(x_{S j}) = y j`. The
   substitution is `s_{(v,false)} ↦ x_v`, `s_{(v,true)} ↦ 1 − x_v`,
   `s_{(j,z)} ↦ ∏_i [x_{S j i} = z i]` (degree `k`); every substituted clause either vanishes on
   the whole cube (`bool_complete`) or depends only on `x_{S j}` and vanishes where constraint
   `j` holds (`local_complete`).
2. **`presence_hard_random`**: for `P = maj5`, `m ≤ Δn`, `Δ ≥ 1`, `n ≥ 46080MΛ`, all but a
   `(128K⁴ + 144MΛ)/n` fraction of the wirings have, for every `y`, every Res(⊕) refutation of
   `gCNF maj5 S y` of size `≥ exp(⌊⌊n/(72MΛ)⌋/5⌋² / (2048(2n + 16m)))`.
3. **`undeniable_iff_unsat`**, **`refutation_certifies_presence`**: for the guarded learner at
   `t = 1`, with the full-port lesson `W* = univ` added to `E(S, y)`, the state `ind W*` is lived
   with `W*` as its only writer, and `W*` is undeniable iff `gCNF P S y` is unsatisfiable iff the
   constraints `P(x_{S j}) = y j` have no solution. A Res(⊕) refutation of `gCNF` is therefore a
   proof of presence of `W*`.
4. **`card_sat_targets_le`**: for each wiring, at most `2^n` of the `2^m` targets are satisfiable.
5. **`presence_receipt_random`**: the combination, in learning language.
-/

set_option linter.unusedSectionVars false

namespace PresenceHard

open Finset MvPolynomial HardHalf PCLower

/-! ## The exact-cover CNF of a set system -/

section EC

variable {ι π : Type*} [Fintype ι] [DecidableEq ι]

/-- The covering clause of port `p`: some lesson through `p` is selected. -/
def posClause (mem : ι → π → Bool) (p : π) : Clause ι :=
  (univ.filter fun i => mem i p = true).image fun i => (i, true)

/-- The exact-cover CNF: for every port, the covering clause and, for each pair of distinct
lessons through the port, the packing clause `¬s_i ∨ ¬s_i'`. -/
def ecCNF (mem : ι → π → Bool) : Set (Clause ι) :=
  {C | ∃ p, C = posClause mem p} ∪
    {C | ∃ p i i', i ≠ i' ∧ mem i p = true ∧ mem i' p = true ∧ C = {(i, false), (i', false)}}

/-- `β` selects exactly one lesson through `p`. -/
def ExactAt (mem : ι → π → Bool) (β : ι → Bool) (p : π) : Prop :=
  ∃! i, mem i p = true ∧ β i = true

/-- Every clause of the exact-cover CNF belongs to a port: its variables are lessons through the
port, and it is satisfied wherever exactly one lesson through the port is selected. -/
theorem ecCNF_port {mem : ι → π → Bool} {C : Clause ι} (hC : C ∈ ecCNF mem) :
    ∃ p, (∀ l ∈ C, mem l.1 p = true) ∧ ∀ β, ExactAt mem β p → C.Sat β := by
  rcases hC with ⟨p, rfl⟩ | ⟨p, i, i', hne, hi, hi', rfl⟩
  · refine ⟨p, ?_, ?_⟩
    · intro l hl
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hl
      exact (mem_filter.1 hi).2
    · rintro β ⟨i, ⟨hi, hβ⟩, -⟩
      exact ⟨(i, true), mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩, rfl⟩, hβ⟩
  · refine ⟨p, ?_, ?_⟩
    · intro l hl
      rcases mem_insert.1 hl with rfl | hl
      · exact hi
      · rw [mem_singleton.1 hl]; exact hi'
    · rintro β ⟨u, -, hu⟩
      by_cases h : β i = true
      · refine ⟨(i', false), by simp, ?_⟩
        by_contra h'
        have h'' : β i' = true := by simpa using h'
        exact hne ((hu i ⟨hi, h⟩).trans (hu i' ⟨hi', h''⟩).symm)
      · exact ⟨(i, false), by simp, by simpa using h⟩

/-- A point satisfies the exact-cover CNF iff it selects exactly one lesson through every port. -/
theorem ecCNF_sat_iff (mem : ι → π → Bool) (β : ι → Bool) :
    (∀ C ∈ ecCNF mem, C.Sat β) ↔ ∀ p, ExactAt mem β p := by
  constructor
  · intro h p
    obtain ⟨l, hl, hβ⟩ := h _ (Or.inl ⟨p, rfl⟩)
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hl
    have hip := (mem_filter.1 hi).2
    refine ⟨i, ⟨hip, hβ⟩, fun i' ⟨hi', hβ'⟩ => ?_⟩
    by_contra hne
    obtain ⟨l', hl', hβl⟩ := h _ (Or.inr ⟨p, i', i, hne, hi', hip, rfl⟩)
    rcases mem_insert.1 hl' with rfl | hl'
    · simp only at hβl; rw [hβl] at hβ'; exact absurd hβ' (by simp)
    · rw [mem_singleton.1 hl'] at hβl
      simp only at hβl hβ; rw [hβl] at hβ; exact absurd hβ (by simp)
  · intro h C hC
    obtain ⟨p, -, hp⟩ := ecCNF_port hC
    exact hp β (h p)

/-- Width of the exact-cover CNF: the largest number of lessons through a port (and `2`). -/
theorem ecCNF_width (mem : ι → π → Bool) {w : ℕ} (h2 : 2 ≤ w)
    (hp : ∀ p, (univ.filter fun i => mem i p = true).card ≤ w) : ∀ C ∈ ecCNF mem, C.card ≤ w := by
  rintro C (⟨p, rfl⟩ | ⟨p, i, i', -, -, -, rfl⟩)
  · exact card_image_le.trans (hp p)
  · exact (card_insert_le _ _).trans (by simp; omega)

/-- Exactness is invariant under renaming the lessons. -/
theorem exactAt_equiv {κ : Type*} (e : κ ≃ ι) (mem : κ → π → Bool) (β : κ → Bool) (p : π) :
    ExactAt (fun i p => mem (e.symm i) p) (fun i => β (e.symm i)) p ↔ ExactAt mem β p := by
  constructor
  · rintro ⟨i, hi, hu⟩
    refine ⟨e.symm i, hi, fun L hL => ?_⟩
    have := hu (e L) (by simpa using hL)
    rw [← this]; simp
  · rintro ⟨L, hL, hu⟩
    refine ⟨e L, by simpa using hL, fun i hi => ?_⟩
    have := hu (e.symm i) hi
    rw [← this]; simp

end EC

/-! ## The indicator-gadget curriculum -/

variable {k n m : ℕ}

/-- Ports: `u_v` (`inl v`), `q_j` (`inr (inl j)`), `(j, i, b)` (`inr (inr (j, i, b))`). -/
abbrev Port (k n m : ℕ) := Fin n ⊕ (Fin m ⊕ (Fin m × Fin k × Bool))

/-- Lessons: the variable lessons `(v, c)` and the constraint lessons `(j, z)` with
`P z = y j`. -/
abbrev Les (n : ℕ) (P : (Fin k → Bool) → Bool) (y : Fin m → Bool) :=
  (Fin n × Bool) ⊕ {q : Fin m × (Fin k → Bool) // P q.2 = y q.1}

variable {P : (Fin k → Bool) → Bool} {y : Fin m → Bool}

/-- Port membership: `(v, c) = {u_v} ∪ {(j, i, c) : S j i = v}`, `(j, z) = {q_j} ∪ {(j, i, z i)}`. -/
def lmem (S : WiringK k n m) : Les n P y → Port k n m → Bool
  | .inl (v, _), .inl v' => decide (v = v')
  | .inl (v, c), .inr (.inr (j, i, b)) => decide (b = c ∧ S j i = v)
  | .inr q, .inr (.inl j) => decide (q.1.1 = j)
  | .inr q, .inr (.inr (j, i, b)) => decide (q.1.1 = j ∧ q.1.2 i = b)
  | .inl _, .inr (.inl _) => false
  | .inr _, .inl _ => false

variable (n P y) in
/-- The number of lessons (= variables of the exact-cover CNF). -/
noncomputable def gN : ℕ := Fintype.card (Les n P y)

variable (n P y) in
/-- The indexing of the lessons by `Fin (gN n P y)`. -/
noncomputable def gEquiv : Les n P y ≃ Fin (gN n P y) := Fintype.equivFin _

/-- Port membership on the CNF variables. -/
noncomputable def gMem (S : WiringK k n m) : Fin (gN n P y) → Port k n m → Bool :=
  fun i p => lmem S ((gEquiv n P y).symm i) p

variable (P) in
/-- **The exact-cover CNF `G` of the indicator-gadget curriculum.** -/
noncomputable def gCNF (S : WiringK k n m) (y : Fin m → Bool) : Set (Clause (Fin (gN n P y))) :=
  ecCNF (gMem (P := P) (y := y) S)

/-! ### The substitution -/

variable (F : Type*) [Field F]

/-- `ψ`: `(v, false) ↦ x_v`, `(v, true) ↦ 1 − x_v`, `(j, z) ↦ ∏_i [x_{S j i} = z i]`. -/
noncomputable def psiL (S : WiringK k n m) : Les n P y → MvPolynomial (Fin n) F
  | .inl (v, c) => if c then 1 - X v else X v
  | .inr q => ∏ i : Fin k, if q.1.2 i then X (S q.1.1 i) else 1 - X (S q.1.1 i)

/-- The Boolean value of `ψ` at the point `α`. -/
def betaL (S : WiringK k n m) (α : Fin n → Bool) : Les n P y → Bool
  | .inl (v, c) => xor (α v) c
  | .inr q => decide (∀ i, α (S q.1.1 i) = q.1.2 i)

variable {F}

theorem eval_psiL (S : WiringK k n m) (α : Fin n → Bool) (L : Les n P y) :
    eval (fun v => bval F (α v)) (psiL F S L) = bval F (betaL S α L) := by
  rcases L with ⟨v, c⟩ | q
  · cases c <;> cases h : α v <;> simp [psiL, betaL, bval, h]
  · simp only [psiL, betaL, map_prod]
    by_cases h : ∀ i, α (S q.1.1 i) = q.1.2 i
    · rw [decide_eq_true h]
      refine prod_eq_one fun i _ => ?_
      have := h i
      cases hq : q.1.2 i <;> simp_all [bval]
    · rw [decide_eq_false h]
      push Not at h
      obtain ⟨i, hi⟩ := h
      refine prod_eq_zero (mem_univ i) ?_
      cases hq : q.1.2 i <;> cases ha : α (S q.1.1 i) <;> simp_all [bval]

theorem totalDegree_psiL (hk : 1 ≤ k) (S : WiringK k n m) (L : Les n P y) :
    (psiL F S L).totalDegree ≤ k := by
  rcases L with ⟨v, c⟩ | q
  · cases c
    · simp only [psiL, Bool.false_eq_true, ↓reduceIte]; rw [totalDegree_X]; exact hk
    · simp only [psiL, ↓reduceIte]
      exact (totalDegree_sub _ _).trans (max_le (by simp) (by rw [totalDegree_X]; exact hk))
  · simp only [psiL]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (if q.1.2 i then X (S q.1.1 i) else 1 - X (S q.1.1 i) :
          MvPolynomial (Fin n) F).totalDegree ≤ ∑ _i : Fin k, 1 := sum_le_sum fun i _ => by
          split_ifs
          · rw [totalDegree_X]
          · exact (totalDegree_sub _ _).trans (max_le (by simp) (by rw [totalDegree_X]))
      _ = k := by simp

/-! ### Exactness of the substituted point -/

/-- At `u_v` exactly one of `A_v`, `B_v` is selected, at every point. -/
theorem exact_u (S : WiringK k n m) (α : Fin n → Bool) (v : Fin n) :
    ExactAt (lmem (P := P) (y := y) S) (betaL S α) (.inl v) := by
  refine ⟨.inl (v, !α v), by simp [lmem, betaL], ?_⟩
  rintro (⟨v', c⟩ | q) ⟨h1, h2⟩
  · simp only [lmem, decide_eq_true_eq] at h1
    subst h1
    simp only [betaL] at h2
    cases c <;> cases h : α v' <;> simp_all
  · simp [lmem] at h1

/-- At `q_j`, where constraint `j` holds, exactly one constraint lesson is selected. -/
theorem exact_q (S : WiringK k n m) (α : Fin n → Bool) (j : Fin m)
    (h : P (fun i => α (S j i)) = y j) :
    ExactAt (lmem (P := P) (y := y) S) (betaL S α) (.inr (.inl j)) := by
  refine ⟨.inr ⟨(j, fun i => α (S j i)), h⟩, by simp [lmem, betaL], ?_⟩
  rintro (⟨v', c⟩ | ⟨⟨j', z⟩, hz⟩) ⟨h1, h2⟩
  · simp [lmem] at h1
  · simp only [lmem, decide_eq_true_eq] at h1
    subst h1
    simp only [betaL, decide_eq_true_eq] at h2
    exact congrArg Sum.inr (Subtype.ext (Prod.ext rfl (funext fun i => (h2 i).symm)))

/-- At `(j, i, b)`, where constraint `j` holds, exactly one lesson is selected. -/
theorem exact_e (S : WiringK k n m) (α : Fin n → Bool) (j : Fin m) (i : Fin k) (b : Bool)
    (h : P (fun i => α (S j i)) = y j) :
    ExactAt (lmem (P := P) (y := y) S) (betaL S α) (.inr (.inr (j, i, b))) := by
  by_cases hb : α (S j i) = b
  · refine ⟨.inr ⟨(j, fun i => α (S j i)), h⟩, by simp [lmem, betaL, hb], ?_⟩
    rintro (⟨v', c⟩ | ⟨⟨j', z⟩, hz⟩) ⟨h1, h2⟩
    · simp only [lmem, decide_eq_true_eq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      simp [betaL, hb] at h2
    · simp only [lmem, decide_eq_true_eq] at h1
      obtain ⟨rfl, -⟩ := h1
      simp only [betaL, decide_eq_true_eq] at h2
      exact congrArg Sum.inr (Subtype.ext (Prod.ext rfl (funext fun i => (h2 i).symm)))
  · refine ⟨.inl (S j i, b), ?_, ?_⟩
    · simp only [lmem, betaL, decide_true, true_and]
      cases b <;> simp_all
    · rintro (⟨v', c⟩ | ⟨⟨j', z⟩, hz⟩) ⟨h1, h2⟩
      · simp only [lmem, decide_eq_true_eq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        rfl
      · simp only [lmem, decide_eq_true_eq] at h1
        obtain ⟨rfl, hzi⟩ := h1
        simp only [betaL, decide_eq_true_eq] at h2
        exact absurd ((h2 i).trans hzi) hb

/-- Lessons through `q_j` or `(j, i, b)` are selected according to `x_{S j}` only. -/
theorem betaL_local (S : WiringK k n m) {α β : Fin n → Bool} {j : Fin m}
    (hαβ : ∀ i, α (S j i) = β (S j i)) {p : Port k n m}
    (hp : p = .inr (.inl j) ∨ ∃ i b, p = .inr (.inr (j, i, b))) {L : Les n P y}
    (hL : lmem S L p = true) : betaL S α L = betaL S β L := by
  rcases hp with rfl | ⟨i, b, rfl⟩
  · rcases L with ⟨v, c⟩ | ⟨⟨j', z⟩, hz⟩
    · simp [lmem] at hL
    · simp only [lmem, decide_eq_true_eq] at hL
      subst hL
      simp only [betaL, hαβ]
  · rcases L with ⟨v, c⟩ | ⟨⟨j', z⟩, hz⟩
    · simp only [lmem, decide_eq_true_eq] at hL
      obtain ⟨-, rfl⟩ := hL
      simp only [betaL, hαβ]
    · simp only [lmem, decide_eq_true_eq] at hL
      obtain ⟨rfl, -⟩ := hL
      simp only [betaL, hαβ]

/-! ### Transfer -/

/-- The substitution on the CNF variables. -/
noncomputable def psiG (S : WiringK k n m) : Fin (gN n P y) → MvPolynomial (Fin n) F :=
  fun i => psiL F S ((gEquiv n P y).symm i)

theorem eval_bind_psiG (S : WiringK k n m) (α : Fin n → Bool)
    (f : MvPolynomial (Fin (gN n P y)) F) :
    eval (fun u => bval F (α u)) (bind₁ (psiG (P := P) (y := y) S) f) =
      eval (fun i => bval F (betaL S α ((gEquiv n P y).symm i))) f := by
  rw [eval_bind₁']
  simp only [psiG, eval_psiL]

/-- **Transfer.** Over any field, a degree-`D` PC refutation of the exact-cover CNF of the
indicator-gadget curriculum gives a degree-`k · max(D, 2)` PC refutation of the canonical CNF of
`P(x_{S j}) = y j`. -/
theorem gadget_to_canon (hk : 1 ≤ k) (S : WiringK k n m) {D : ℕ}
    (h : PCRefutes (clausePoly F '' gCNF P S y) D) :
    PCRefutes (clausePoly F '' canonCNFk P S y) (k * max D 2) := by
  set Ax := clausePoly F '' canonCNFk P S y
  set D' := k * max D 2 with hD'
  have h2 : 2 ≤ D' := by
    have := Nat.mul_le_mul hk (le_max_right D 2); omega
  have hkD : k ≤ D' := by
    have := Nat.mul_le_mul_left k (show 1 ≤ max D 2 by omega); omega
  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- no variables: the gadget CNF has no clauses
    subst hn
    exfalso
    refine pc_sound (fun _ => false) ?_ h
    rintro _ ⟨C, hC, rfl⟩
    obtain ⟨p, -⟩ := ecCNF_port hC
    rcases p with v | j | ⟨j, i, b⟩
    · exact v.elim0
    · exact (S j ⟨0, hk⟩).elim0
    · exact (S j ⟨0, hk⟩).elim0
  have h0 : PCDerivable Ax D' 0 := pc_zero_of_var ⟨0, hn⟩ h2
  have he : ∀ i, (psiG (F := F) (P := P) (y := y) S i).totalDegree ≤ k :=
    fun i => totalDegree_psiL hk S _
  have := pc_subst (Ax := Ax) (psiG S) he (Nat.mul_le_mul_left k (le_max_left D 2)) ?_ ?_ h
  · rw [map_one] at this; exact this
  · -- the substituted clauses
    rintro _ ⟨C, hC, rfl⟩ hdC
    have hdeg : (bind₁ (psiG (F := F) (P := P) (y := y) S) (clausePoly F C)).totalDegree ≤ D' :=
      (totalDegree_bind₁_le _ he _).trans
        ((Nat.mul_le_mul_left k hdC).trans (Nat.mul_le_mul_left k (le_max_left D 2)))
    obtain ⟨p, hmem, hsat⟩ := ecCNF_port hC
    have hz : ∀ α : Fin n → Bool, ExactAt (lmem (P := P) (y := y) S) (betaL S α) p →
        eval (fun v => bval F (α v))
          (bind₁ (psiG (F := F) (P := P) (y := y) S) (clausePoly F C)) = 0 := by
      intro α hα
      rw [eval_bind_psiG]
      exact (eval_clausePoly (F := F) C (fun i => betaL S α ((gEquiv n P y).symm i))).2
        (hsat _ ((exactAt_equiv (gEquiv n P y) _ _ p).2 hα))
    have hloc : ∀ j, (p = .inr (.inl j) ∨ ∃ i b, p = .inr (.inr (j, i, b))) →
        ∀ α β : Fin n → Bool, (∀ i, α (S j i) = β (S j i)) →
          eval (fun v => bval F (α v)) (bind₁ (psiG (F := F) (P := P) (y := y) S) (clausePoly F C)) =
            eval (fun v => bval F (β v))
              (bind₁ (psiG (F := F) (P := P) (y := y) S) (clausePoly F C)) := by
      intro j hp α β hαβ
      rw [eval_bind_psiG, eval_bind_psiG]
      exact eval_clausePoly_congr C fun l hl => betaL_local S hαβ hp (hmem l hl)
    rcases p with v | j | ⟨j, i, b⟩
    · exact bool_complete h2 h0 hdeg fun α => hz α (exact_u S α v)
    · exact local_complete P S y j hkD h2 h0 hdeg (hloc j (Or.inl rfl))
        fun α hα => hz α (exact_q S α j hα)
    · exact local_complete P S y j hkD h2 h0 hdeg (hloc j (Or.inr ⟨i, b, rfl⟩))
        fun α hα => hz α (exact_e S α j i b hα)
  · -- the substituted Boolean axioms
    intro _ i
    refine bool_complete h2 h0 ((totalDegree_sub _ _).trans (max_le ((totalDegree_pow _ _).trans
      ?_) ((he i).trans hkD))) fun α => ?_
    · have := he i
      have : 2 * k ≤ D' := by rw [hD', mul_comm k]; exact Nat.mul_le_mul_right k (le_max_right D 2)
      omega
    · rw [map_sub, map_pow]
      simp only [psiG, eval_psiL]
      cases betaL S α ((gEquiv n P y).symm i) <;> simp [bval]

/-! ### Width and number of variables -/

/-- Renaming does not change the number of lessons through a port. -/
theorem card_gMem (S : WiringK k n m) (p : Port k n m) :
    (univ.filter fun i => gMem (P := P) (y := y) S i p = true).card =
      (univ.filter fun L : Les n P y => lmem S L p = true).card :=
  card_equiv (gEquiv n P y).symm fun i => by rw [mem_filter, mem_filter]; simp [gMem]

/-- **Width of `G`.** If at most `w` patterns `z` have `P z = b`, and at most `w − 1` have in
addition `z i = c`, then every clause of `gCNF P S y` has at most `max(w, 2)` literals. -/
theorem gCNF_width (S : WiringK k n m) {w : ℕ} (h2 : 2 ≤ w)
    (hq : ∀ b, (univ.filter fun z : Fin k → Bool => P z = b).card ≤ w)
    (he : ∀ b i c, (univ.filter fun z : Fin k → Bool => P z = b ∧ z i = c).card + 1 ≤ w) :
    ∀ C ∈ gCNF P S y, C.card ≤ w := by
  refine ecCNF_width _ h2 fun p => ?_
  rw [card_gMem]
  rcases p with v | j | ⟨j, i, b⟩
  · refine (card_le_card (t := {.inl (v, false), .inl (v, true)}) ?_).trans
      ((card_insert_le _ _).trans (by simp; omega))
    intro L hL
    replace hL := (mem_filter.1 hL).2
    rcases L with ⟨v', c⟩ | q
    · simp only [lmem, decide_eq_true_eq] at hL
      subst hL
      cases c <;> simp
    · simp [lmem] at hL
  · refine (card_le_card_of_injOn (t := univ.filter fun z : Fin k → Bool => P z = y j)
      (fun L => Sum.elim (fun _ _ => false) (fun q => q.1.2) L) ?_ ?_).trans (hq (y j))
    · intro L hL
      replace hL := (mem_filter.1 (mem_coe.1 hL)).2
      rcases L with ⟨v', c⟩ | ⟨⟨j', z⟩, hz⟩
      · simp [lmem] at hL
      · simp only [lmem, decide_eq_true_eq] at hL
        subst hL
        simpa using hz
    · intro L hL L' hL' hf
      replace hL := (mem_filter.1 (mem_coe.1 hL)).2
      replace hL' := (mem_filter.1 (mem_coe.1 hL')).2
      rcases L with ⟨v', c⟩ | ⟨⟨j', z⟩, hz⟩
      · simp [lmem] at hL
      rcases L' with ⟨v'', c'⟩ | ⟨⟨j'', z'⟩, hz'⟩
      · simp [lmem] at hL'
      simp only [lmem, decide_eq_true_eq] at hL hL'
      subst hL hL'
      simp only [Sum.elim_inr] at hf
      subst hf
      rfl
  · refine (card_le_card_of_injOn
      (t := insert none ((univ.filter fun z : Fin k → Bool => P z = y j ∧ z i = b).map
        Function.Embedding.some))
      (fun L => Sum.elim (fun _ => none) (fun q => some q.1.2) L) ?_ ?_).trans
      ((card_insert_le _ _).trans (by rw [card_map]; have := he (y j) i b; omega))
    · intro L hL
      replace hL := (mem_filter.1 (mem_coe.1 hL)).2
      rcases L with ⟨v', c⟩ | ⟨⟨j', z⟩, hz⟩
      · simp
      · simp only [lmem, decide_eq_true_eq] at hL
        obtain ⟨rfl, hzi⟩ := hL
        have hz' : P z = y j' := hz
        simp [hz', hzi]
    · intro L hL L' hL' hf
      replace hL := (mem_filter.1 (mem_coe.1 hL)).2
      replace hL' := (mem_filter.1 (mem_coe.1 hL')).2
      rcases L with ⟨v', c⟩ | ⟨⟨j', z⟩, hz⟩ <;> rcases L' with ⟨v'', c'⟩ | ⟨⟨j'', z'⟩, hz'⟩ <;>
        simp only [lmem, decide_eq_true_eq] at hL hL' <;> simp only [Sum.elim_inl, Sum.elim_inr,
            reduceCtorEq, Option.some.injEq] at hf
      · obtain ⟨rfl, rfl⟩ := hL; obtain ⟨rfl, rfl⟩ := hL'; rfl
      · obtain ⟨rfl, -⟩ := hL; obtain ⟨rfl, -⟩ := hL'; subst hf; rfl

/-- The number of lessons: `2n + ∑_j |P⁻¹(y_j)|`. -/
theorem gN_eq : gN n P y = 2 * n + ∑ j, (univ.filter fun z : Fin k → Bool => P z = y j).card := by
  rw [gN, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun a b => P b = y a),
    Fintype.card_sigma]
  simp only [Fintype.card_subtype]
  ring

theorem maj5_card (b : Bool) : (univ.filter fun z : Fin 5 → Bool => maj5 z = b).card = 16 := by
  revert b; decide

theorem maj5_card_pos (b : Bool) (i : Fin 5) (c : Bool) :
    (univ.filter fun z : Fin 5 → Bool => maj5 z = b ∧ z i = c).card ≤ 11 := by
  revert b i c; decide

/-- For `maj5`, `G` has `2n + 16m` variables. -/
theorem gN_maj5 (y : Fin m → Bool) : gN n maj5 y = 2 * n + 16 * m := by
  rw [gN_eq]; simp [maj5_card]; ring

/-- For `maj5`, `G` has width `16`. -/
theorem gCNF_maj5_width (S : WiringK 5 n m) (y : Fin m → Bool) :
    ∀ C ∈ gCNF maj5 S y, C.card ≤ 16 :=
  gCNF_width S (by norm_num) (fun b => (maj5_card b).le)
    (fun b i c => by have := maj5_card_pos b i c; omega)

/-! ## Res(⊕) size on random wirings -/

/-- PC hardness of the canonical CNF transfers to `G`, with the degree divided by `5`. -/
theorem gadget_pcHard {S : Wiring n m} {a : ℕ} (hH : PCHard maj5 S a) (ha : 10 ≤ a)
    (y : Fin m → Bool) : ¬ PCRefutes (clausePoly (ZMod 2) '' gCNF maj5 S y) (a / 5) := by
  intro h
  have h1 := hH (ZMod 2) y _ (by rw [← canonCNFk_eq]; exact gadget_to_canon (by norm_num) S h)
  rw [max_eq_left (by omega : 2 ≤ a / 5)] at h1
  omega

open Classical in
/-- **Presence is exponentially hard to certify in Res(⊕) (random wirings).** With
`m ≤ Δn`, `Δ ≥ 1` and `n ≥ 46080MΛ`, all but a `(128K⁴ + 144MΛ)/n` fraction of the `maj5`
wirings have, for every target `y`, every Res(⊕) refutation of the exact-cover CNF `G` of the
indicator-gadget curriculum of size `≥ exp(⌊⌊n/(72MΛ)⌋/5⌋² / (2048(2n + 16m)))`. -/
theorem presence_hard_random {Δ : ℝ} (hΔ : 1 ≤ Δ) (hm : (m : ℝ) ≤ Δ * n)
    (hn : 46080 * Mc Δ * Lc Δ ≤ n) :
    ((univ.filter fun S : Wiring n m => ¬ ∀ (y : Fin m → Bool) (l : List (LinClause (gN n maj5 y))),
        ResLin (gCNF maj5 S y) l → (∅ : LinClause (gN n maj5 y)) ∈ l →
          Real.exp ((((n / (72 * Mc Δ * Lc Δ)) / 5 : ℕ) : ℝ) ^ 2 / (2048 * (2 * n + 16 * m))) ≤
            l.length).card : ℝ) ≤
      (128 * Kc Δ ^ 4 + 144 * Mc Δ * Lc Δ) / n * Fintype.card (Wiring n m) := by
  refine le_trans (Nat.cast_le.2 (card_le_card ?_)) (maj5_pc_hardness_random hΔ hm
    (le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))) hn))
  intro S hS
  simp only [mem_filter, mem_univ, true_and] at hS ⊢
  intro h
  apply hS
  intro y l hl hbot
  set a := n / (72 * Mc Δ * Lc Δ)
  have hK1 := one_le_Kc hΔ
  have hMpos : 1 ≤ Mc Δ := by
    have : (1 : ℝ) ≤ Mc Δ := by
      have : 64 * Kc Δ ^ 4 ≤ (Mc Δ : ℝ) := Nat.le_ceil _
      nlinarith [one_le_pow₀ (n := 4) hK1]
    exact_mod_cast this
  have hΛ : 4 ≤ Lc Δ := by simp [Lc]
  have ha : 640 ≤ a := by
    have hN : 0 < 72 * Mc Δ * Lc Δ := by positivity
    rw [Nat.le_div_iff_mul_le hN]
    nlinarith
  have hP := pangDegreeSize_holds (gN n maj5 y) (gCNF maj5 S y) 16 (a / 5)
    (gCNF_maj5_width S y) (by omega) (gadget_pcHard h (by omega) y) l hl hbot
  have hN : ((gN n maj5 y : ℕ) : ℝ) = 2 * n + 16 * m := by rw [gN_maj5]; push_cast; ring
  rw [hN] at hP
  exact hP

/-! ## The learning side: presence of the full-port lesson -/

/-- The lesson `L` as a set of ports. -/
def lessonSet (S : WiringK k n m) (L : Les n P y) : Finset (Port k n m) :=
  univ.filter fun p => lmem S L p = true

variable (P) in
/-- The indicator-gadget curriculum `E(S, y)`, as a multiset of port sets. -/
def curr (S : WiringK k n m) (y : Fin m → Bool) : Multiset (Finset (Port k n m)) :=
  (univ : Finset (Les n P y)).val.map (lessonSet S)

/-- The full-port lesson `W*`. -/
def Wstar : Finset (Port k n m) := univ

theorem le_map_exists {α β : Type*} [DecidableEq β] (f : α → β) :
    ∀ (s : Multiset α) {T : Multiset β}, T ≤ s.map f → ∃ u ≤ s, T = u.map f := by
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    intro T hT
    exact ⟨0, le_rfl, by simpa using hT⟩
  | cons a s ih =>
    intro T hT
    rw [Multiset.map_cons] at hT
    by_cases ha : f a ∈ T
    · have h1 : T.erase (f a) ≤ s.map f := by
        have := Multiset.erase_le_erase (f a) hT
        rwa [Multiset.erase_cons_head] at this
      obtain ⟨u, hu, hT'⟩ := ih h1
      refine ⟨a ::ₘ u, Multiset.cons_le_cons a hu, ?_⟩
      rw [Multiset.map_cons, ← hT', Multiset.cons_erase ha]
    · obtain ⟨u, hu, rfl⟩ := ih ((Multiset.le_cons_of_notMem ha).1 hT)
      exact ⟨u, hu.trans (Multiset.le_cons_self s a), rfl⟩

theorem cnt_map_finset (S : WiringK k n m) (U : Finset (Les n P y)) (p : Port k n m) :
    D1.cnt (U.val.map (lessonSet S)) p = (U.filter fun L => lmem S L p = true).card := by
  unfold D1.cnt
  rw [Multiset.filter_map, Multiset.card_map]
  simp only [Function.comp_def, lessonSet, mem_filter, mem_univ, true_and]
  rfl

/-- **Exact covers of `E(S, y)` are the points selecting exactly one lesson per port.** -/
theorem exactCover_iff (S : WiringK k n m) :
    (∃ T ≤ curr P S y, D1.cnt T = D1.ind (Wstar : Finset (Port k n m))) ↔
      ∃ β : Les n P y → Bool, ∀ p, ExactAt (lmem S) β p := by
  constructor
  · rintro ⟨T, hle, hcnt⟩
    obtain ⟨u, hu, rfl⟩ := le_map_exists _ _ hle
    have hnd : u.Nodup := Multiset.nodup_of_le hu univ.nodup
    set U : Finset (Les n P y) := ⟨u, hnd⟩
    refine ⟨fun L => decide (L ∈ U), fun p => ?_⟩
    have h1 := congrFun hcnt p
    rw [show u = U.val from rfl, cnt_map_finset] at h1
    simp only [D1.ind, Wstar, mem_univ, ite_true] at h1
    obtain ⟨a, ha⟩ := card_eq_one.1 h1
    have haU : a ∈ U.filter fun L => lmem S L p = true := by rw [ha]; exact mem_singleton_self a
    refine ⟨a, ⟨(mem_filter.1 haU).2, by simpa using (mem_filter.1 haU).1⟩, ?_⟩
    rintro L ⟨hL, hβ⟩
    have : L ∈ U.filter fun L => lmem S L p = true :=
      mem_filter.2 ⟨by simpa using hβ, hL⟩
    rw [ha] at this
    exact mem_singleton.1 this
  · rintro ⟨β, hβ⟩
    set U := univ.filter fun L => β L = true
    refine ⟨U.val.map (lessonSet S), Multiset.map_le_map (by
      rw [Finset.filter_val]; exact Multiset.filter_le _ _), funext fun p => ?_⟩
    rw [cnt_map_finset]
    simp only [D1.ind, Wstar, mem_univ, ite_true]
    obtain ⟨i, ⟨hi, hβi⟩, hu⟩ := hβ p
    refine card_eq_one.2 ⟨i, ?_⟩
    ext L
    simp only [U, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; exact hu L ⟨h2, h1⟩
    · rintro rfl; exact ⟨hβi, hi⟩

/-- `G` is satisfiable iff `E(S, y)` has an exact cover. -/
theorem gCNF_sat_iff (S : WiringK k n m) :
    (∃ β : Fin (gN n P y) → Bool, ∀ C ∈ gCNF P S y, C.Sat β) ↔
      ∃ β : Les n P y → Bool, ∀ p, ExactAt (lmem S) β p := by
  simp only [gCNF, ecCNF_sat_iff]
  constructor
  · rintro ⟨β, hβ⟩
    refine ⟨fun L => β (gEquiv n P y L), fun p => ?_⟩
    rw [← exactAt_equiv (gEquiv n P y)]
    simp only [Equiv.apply_symm_apply]
    exact hβ p
  · rintro ⟨β, hβ⟩
    exact ⟨fun i => β ((gEquiv n P y).symm i),
      fun p => (exactAt_equiv (gEquiv n P y) _ _ p).2 (hβ p)⟩

/-- **`E(S, y)` has an exact cover iff the constraints `P(x_{S j}) = y j` have a solution.** -/
theorem exact_iff_sat (S : WiringK k n m) :
    (∃ β : Les n P y → Bool, ∀ p, ExactAt (lmem S) β p) ↔
      ∃ x : Fin n → Bool, ∀ j, P (fun i => x (S j i)) = y j := by
  constructor
  · rintro ⟨β, hβ⟩
    refine ⟨fun v => β (.inl (v, false)), fun j => ?_⟩
    obtain ⟨L, ⟨hL, hβL⟩, -⟩ := hβ (.inr (.inl j))
    rcases L with ⟨v, c⟩ | ⟨⟨j', z⟩, hz⟩
    · simp [lmem] at hL
    simp only [lmem, decide_eq_true_eq] at hL
    subst hL
    have hzx : (fun i => β (.inl (S j' i, false))) = z := by
      funext i
      -- the variable lesson `(S j' i, z i)` is not selected
      have hoff : β (.inl (S j' i, z i)) = false := by
        obtain ⟨M, -, hM⟩ := hβ (.inr (.inr (j', i, z i)))
        by_contra hon
        have e1 := hM (.inl (S j' i, z i)) ⟨by simp [lmem], by simpa using hon⟩
        have e2 := hM (.inr ⟨(j', z), hz⟩) ⟨by simp [lmem], hβL⟩
        rw [← e2] at e1
        exact absurd e1 (by simp)
      cases hzi : z i
      · rw [hzi] at hoff; exact hoff
      · rw [hzi] at hoff
        obtain ⟨M, ⟨hM1, hM2⟩, -⟩ := hβ (.inl (S j' i))
        rcases M with ⟨v, c⟩ | q
        · simp only [lmem, decide_eq_true_eq] at hM1
          subst hM1
          cases c
          · exact hM2
          · rw [hM2] at hoff; exact absurd hoff (by simp)
        · simp [lmem] at hM1
    rw [hzx]; exact hz
  · rintro ⟨x, hx⟩
    refine ⟨betaL S x, fun p => ?_⟩
    rcases p with v | j | ⟨j, i, b⟩
    · exact exact_u S x v
    · exact exact_q S x j (hx j)
    · exact exact_e S x j i b (hx j)

theorem curr_sub (S : WiringK k n m) :
    ∀ T ∈ curr P S y, T ⊆ (Wstar : Finset (Port k n m)) ∧ T.Nonempty := by
  intro T hT
  obtain ⟨L, -, rfl⟩ := Multiset.mem_map.1 hT
  refine ⟨subset_univ _, ?_⟩
  rcases L with ⟨v, c⟩ | q
  · exact ⟨.inl v, by simp [lessonSet, lmem]⟩
  · exact ⟨.inr (.inl q.1.1), by simp [lessonSet, lmem]⟩

/-- **The witness gadget on `E(S, y)`.** For the guarded learner at `t = 1` (any cap `C ≥ 1`), with
the full-port lesson `W*` added to `E(S, y)`: the state `ind W*` is lived with `W*` as its only
writer, and `W*` is undeniable iff `G = gCNF P S y` is unsatisfiable iff the constraints
`P(x_{S j}) = y j` have no solution. -/
theorem undeniable_iff_unsat (hn : 0 < n) {C : ℕ} (hC : 1 ≤ C) (S : WiringK k n m) :
    D1.Lived 1 C (Wstar ::ₘ curr P S y) (D1.ind Wstar) {Wstar} ∧
      (D1.Undeniable 1 C (Wstar ::ₘ curr P S y) (D1.ind Wstar) Wstar ↔
        ¬ ∃ β : Fin (gN n P y) → Bool, ∀ Cl ∈ gCNF P S y, Cl.Sat β) ∧
      (D1.Undeniable 1 C (Wstar ::ₘ curr P S y) (D1.ind Wstar) Wstar ↔
        ¬ ∃ x : Fin n → Bool, ∀ j, P (fun i => x (S j i)) = y j) := by
  obtain ⟨hL, hU⟩ := D1.witness_presence hC (curr_sub S) ⟨.inl ⟨0, hn⟩, mem_univ _⟩
  rw [exactCover_iff] at hU
  refine ⟨hL, ?_, ?_⟩
  · rw [hU, gCNF_sat_iff]
  · rw [hU, exact_iff_sat]

/-- **A Res(⊕) refutation of `G` is a proof of presence**: it certifies that `W*` is undeniable. -/
theorem refutation_certifies_presence (hn : 0 < n) {C : ℕ} (hC : 1 ≤ C) (S : WiringK k n m)
    {l : List (LinClause (gN n P y))} (hl : ResLin (gCNF P S y) l)
    (hbot : (∅ : LinClause (gN n P y)) ∈ l) :
    D1.Undeniable 1 C (Wstar ::ₘ curr P S y) (D1.ind Wstar) Wstar := by
  rw [(undeniable_iff_unsat hn hC S).2.1]
  rintro ⟨β, hβ⟩
  obtain ⟨q, hq, -⟩ := resLin_sound hβ hl ∅ hbot
  simp at hq

/-- **Most targets are unsatisfiable**: for every wiring, at most `2^n` of the `2^m` targets `y`
admit a solution of `P(x_{S j}) = y j` (first moment). -/
theorem card_sat_targets_le (P : (Fin k → Bool) → Bool) (S : WiringK k n m) :
    (univ.filter fun y : Fin m → Bool => ∃ x : Fin n → Bool, ∀ j, P (fun i => x (S j i)) = y j).card
      ≤ 2 ^ n := by
  calc _ ≤ (univ.image fun (x : Fin n → Bool) (j : Fin m) => P (fun i => x (S j i))).card := by
        refine card_le_card fun y hy => ?_
        obtain ⟨x, hx⟩ := (mem_filter.1 hy).2
        exact mem_image.2 ⟨x, mem_univ _, funext hx⟩
    _ ≤ (univ : Finset (Fin n → Bool)).card := card_image_le
    _ = 2 ^ n := by simp

open Classical in
/-- **Theorem (presence of the full-port lesson is exponentially hard to certify in Res(⊕)).**
Let `m ≤ Δn`, `Δ ≥ 1`, `n ≥ 46080MΛ`. All but a `(128K⁴ + 144MΛ)/n` fraction of the `maj5`
wirings `S` satisfy, for every target `y` and every cap `C ≥ 1` of the guarded `t = 1` learner
on the curriculum `W* ::ₘ E(S, y)`:
* the state `ind W*` is lived with `W*` as its only writer;
* `W*` is undeniable iff `P(x_{S j}) = y j` has no solution (true for all but `2^n` of the `2^m`
  targets, `card_sat_targets_le`);
* every Res(⊕) refutation of the exact-cover CNF `G` (a Res(⊕) proof that `W*` is undeniable,
  `refutation_certifies_presence`) has at least `exp(⌊⌊n/(72MΛ)⌋/5⌋² / (2048(2n + 16m)))` lines. -/
theorem presence_receipt_random {Δ : ℝ} (hΔ : 1 ≤ Δ) (hm : (m : ℝ) ≤ Δ * n)
    (hn : 46080 * Mc Δ * Lc Δ ≤ n) :
    ((univ.filter fun S : Wiring n m => ¬ ∀ (y : Fin m → Bool) (C : ℕ), 1 ≤ C →
        D1.Lived 1 C (Wstar ::ₘ curr maj5 S y) (D1.ind Wstar) {Wstar} ∧
        (D1.Undeniable 1 C (Wstar ::ₘ curr maj5 S y) (D1.ind Wstar) Wstar ↔
          ¬ ∃ x : Fin n → Bool, ∀ j, maj5 (fun i => x (S j i)) = y j) ∧
        ∀ l : List (LinClause (gN n maj5 y)), ResLin (gCNF maj5 S y) l →
          (∅ : LinClause (gN n maj5 y)) ∈ l →
            Real.exp ((((n / (72 * Mc Δ * Lc Δ)) / 5 : ℕ) : ℝ) ^ 2 / (2048 * (2 * n + 16 * m))) ≤
              l.length).card : ℝ) ≤
      (128 * Kc Δ ^ 4 + 144 * Mc Δ * Lc Δ) / n * Fintype.card (Wiring n m) := by
  have hn0 : 0 < n := by
    have hM : 0 < Mc Δ := by
      have hK1 := one_le_Kc hΔ
      have : (1 : ℝ) ≤ Mc Δ := by
        have : 64 * Kc Δ ^ 4 ≤ (Mc Δ : ℝ) := Nat.le_ceil _
        nlinarith [one_le_pow₀ (n := 4) hK1]
      exact_mod_cast (show (0 : ℝ) < Mc Δ by linarith)
    have hΛ : 0 < Lc Δ := by simp [Lc]
    have : 0 < 46080 * Mc Δ * Lc Δ := by positivity
    omega
  refine le_trans (Nat.cast_le.2 (card_le_card ?_)) (presence_hard_random hΔ hm hn)
  intro S hS
  simp only [mem_filter, mem_univ, true_and] at hS ⊢
  intro h
  apply hS
  intro y C hC
  obtain ⟨h1, -, h3⟩ := undeniable_iff_unsat (P := maj5) (y := y) hn0 hC S
  exact ⟨h1, h3, h y⟩

end PresenceHard
