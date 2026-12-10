import ArrowPair
import Mathlib.Tactic.DeriveFintype

/-! # The universal projection lemma: one curriculum for a pair of CNF projections

This file formalises the project owner's paper lemma (the *universal projection lemma*), in the
model of `ArrowPair.lean` (namespace `M2`): ports form a finite type, a curriculum is a list of
lessons (sets of ports), a packing is a sub-multiset of pairwise disjoint lessons,
`arrowA c` is the set of packing unions and `arrowB c` the set of their complements.

Setting. Two CNFs share the input variables `x : Fin n → Bool`: `φU` over the variables
`Fin n ⊕ WU` and `φV` over `Fin n ⊕ WV`, for any finite types `WU`, `WV` of witness variables. A
CNF is a list of clauses, a clause a list of literals, a literal a variable with a polarity
(`Lit`); `Satisfies φ a` : every clause of `φ` has a literal made true by `a`. The projections of
the two CNFs to the inputs are `Sol φU = {x | ∃ w, φU(x, w)}` and `Sol φV = {x | ∃ w', φV(x, w')}`.

Construction. One curriculum `C = curriculum φU φV`, which depends only on `φU` and `φV`, on the
port type `Port φU φV`:
* the shared input ports `p_i^b` (`Port.inp i b`, `i : Fin n`, `b : Bool`);
* two blocks, U (`Port.u`) and V (`Port.v`), each with its own private ports (`BPort`): one per
  variable (the inputs and the witnesses of that side), one per clause and one per occurrence (a
  clause and a position in it) of the CNF of that side;
* the lessons of a block (named by `BLabel`, ports `lesson`): for a variable `v` and a value `b`,
  the port of `v`, the occurrences whose literal is made false by `v := b` and, if `v` is the
  input `i`, the input port `p_i^b` on side U (`lessonU`) and `p_i^{¬b}` on side V (`lessonV`);
  for an occurrence, the pair {port of its clause, port of the occurrence}; for an occurrence, its
  singleton.

The curriculum lists each distinct lesson once (the image of the labels, as a list without
repetition, as in `GadgetCurriculum.lean`). Every lesson contains a private port, so a packing never
uses a lesson twice, and listing a repeated lesson once (for example the two variable lessons of a
witness variable that occurs in no clause) changes no packing union.

The state of an input `x` is `state φU φV x`: all private ports of block U and the input ports
`p_i^{x_i}`; its complement is all private ports of block V and the ports `p_i^{¬x_i}`
(`compl_state`).

Main results
1. `state_mem_arrowA_iff` : `state x ∈ arrowA C ↔ ∃ w, φU(x, w)`.
2. `state_mem_arrowB_iff` : `state x ∈ arrowB C ↔ ∃ w', φV(x, w')`, i.e.
   `univ \ state x ∈ arrowA C ↔ ∃ w', φV(x, w')`.
3. `exists_exactCover_iff` : `C` has an exact cover of all ports iff some `x` has both a
   `φU`-witness and a `φV`-witness. Hence `no_exactCover_of_disjoint`,
   `arrow_inter_eq_empty_of_disjoint` : if no `x` has both, `C` has no exact cover of all ports
   and `arrowA C ∩ arrowB C = ∅`; and `arrow_disjoint_iff_sol` : the pair is disjoint iff
   `Sol φU` and `Sol φV` are.
4. `state_literal_projection` : `state x` is a literal projection of `x`: for every port `p`,
   membership `p ∈ state x` is constantly true, constantly false, `x_i` or `¬x_i` for some `i`
   (explicitly: `u_mem_state`, `v_not_mem_state`, and `inp_mem_state` : `p_i^b ∈ state x ↔
   x_i = b`).
5. `separator_reads` : if `Sol φU` and `Sol φV` are disjoint, every separator `S` of the pair
   (`arrowA C ⊆ S` and `S ∩ arrowB C = ∅`) reads the projection: for `x ∈ Sol φU ∪ Sol φV`,
   `state x ∈ S ↔ x ∈ Sol φU`. Bit-extraction reading, `separator_extracts_bit` : if `f` is
   injective and `Sol φU`, `Sol φV` are `{y | ∃ z, f z = y ∧ z_i = 1}` and
   `{y | ∃ z, f z = y ∧ z_i = 0}` (disjoint, `disjoint_bit_preimages`), then every separator
   recovers the bit: `state (f z) ∈ S ↔ z_i = 1`.

The block lemmas behind 1–3 hold for a block placed in any port type (`exists_sat_of_cover`,
`exists_packing_of_sat`): in a packing whose lessons cover every private port of the block, the
variable lessons give a satisfying assignment; conversely a satisfying assignment gives a packing
of block lessons whose union is the private ports of the block and the input ports of its input
values. Why the two sides read the same `x`: a lesson of block U contains a private port of U, so a
packing of `state x` uses only block U, and its input lesson `(i, b)` covers `p_i^b ∈ state x`,
so `b = x_i`; a lesson of block V covers `p_i^{¬b}`, which lies in the complement iff `b = x_i`.
In an exact cover of all ports, the input values `b_i` (side U) and `b'_i` (side V) satisfy
`{p_i^{b_i}, p_i^{¬b'_i}} = {p_i^0, p_i^1}`, so `b'_i = b_i`.

Not formalised: the Cook–Levin step that turns polynomial-time verifiers into the CNFs `φU`, `φV`
(in 5 the two sets are assumed to be the projections of the given CNFs), and the size of the
curriculum (it has one port per input value, variable, clause and occurrence, and one lesson per
variable value and two per occurrence; no size statement is proved here).
-/

namespace UniversalPair

open Finset M2

/-! ## CNF formulas -/

/-- A literal over the variables `V`: a variable and a polarity (`true` for the literal `v`,
`false` for `¬v`). -/
structure Lit (V : Type*) where
  /-- The variable of the literal. -/
  var : V
  /-- The polarity of the literal: `true` for `v`, `false` for `¬v`. -/
  pos : Bool
  deriving DecidableEq

/-- A clause: a list of literals, read as their disjunction. -/
abbrev Clause (V : Type*) := List (Lit V)

/-- A CNF: a list of clauses, read as their conjunction. -/
abbrev CNF (V : Type*) := List (Clause V)

section CNF

variable {V : Type*}

/-- The assignment `a` satisfies the CNF `φ`: every clause has a literal `l` made true by `a`,
i.e. with `a l.var = l.pos`. -/
def Satisfies (φ : CNF V) (a : V → Bool) : Prop :=
  ∀ C ∈ φ, ∃ l ∈ C, a l.var = l.pos

/-- The occurrences of a CNF: a clause index `j` and a position in the clause `φ[j]`. -/
abbrev Occ (φ : CNF V) := Σ j : Fin φ.length, Fin φ[j].length

/-- The literal at an occurrence. -/
def occLit {φ : CNF V} (o : Occ φ) : Lit V := φ[o.1][o.2]

/-- The projection of a CNF over `Fin n ⊕ W` to its inputs: the inputs `x` that extend to a
satisfying assignment `(x, w)`. -/
def Sol {n : ℕ} {W : Type*} (φ : CNF (Fin n ⊕ W)) : Set (Fin n → Bool) :=
  {x | ∃ w : W → Bool, Satisfies φ (Sum.elim x w)}

end CNF

/-! ## One block -/

/-- The private ports of the block of a CNF `φ`: one per variable, one per clause and one per
occurrence. -/
inductive BPort {V : Type*} (φ : CNF V)
  /-- The port of the variable `v`. -/
  | var (v : V)
  /-- The port of the clause `j`. -/
  | clause (j : Fin φ.length)
  /-- The port of the occurrence `o`. -/
  | occ (o : Occ φ)
  deriving DecidableEq, Fintype

/-- The names of the lessons of the block of a CNF `φ`. -/
inductive BLabel {V : Type*} (φ : CNF V)
  /-- The variable lesson of the variable `v` and the value `b`. -/
  | var (v : V) (b : Bool)
  /-- The clause lesson of the occurrence `o`, in the clause `o.1`. -/
  | clause (o : Occ φ)
  /-- The singleton lesson of the occurrence `o`. -/
  | occ (o : Occ φ)
  deriving DecidableEq, Fintype

section Block

variable {V : Type*} {φ : CNF V}

/-- The private ports of the lesson named by a label: the variable lesson `(v, b)` holds the port
of `v` and the occurrences whose literal is made false by `v := b`; the clause lesson of `o` holds
the port of the clause `o.1` and the occurrence `o`; the singleton lesson of `o` holds `o`. -/
def BLabel.Mem : BLabel φ → BPort φ → Prop
  | .var v _, .var v' => v' = v
  | .var _ _, .clause _ => False
  | .var v b, .occ o => (occLit o).var = v ∧ (occLit o).pos ≠ b
  | .clause _, .var _ => False
  | .clause o, .clause j => j = o.1
  | .clause o, .occ o' => o' = o
  | .occ _, .var _ => False
  | .occ _, .clause _ => False
  | .occ o, .occ o' => o' = o

/-- The labels of the packing of the assignment `a`, given an occurrence `sel j` in every clause
`j`: the variable lessons `(v, a v)`, the clause lessons of the selected occurrences that are true
under `a`, and the singletons of the other true occurrences. -/
def InPack (a : V → Bool) (sel : ∀ j : Fin φ.length, Fin φ[j].length) : BLabel φ → Prop
  | .var v b => b = a v
  | .clause o => a (occLit o).var = (occLit o).pos ∧ o.2 = sel o.1
  | .occ o => a (occLit o).var = (occLit o).pos ∧ o.2 ≠ sel o.1

/-- Membership in the packing of an assignment is decidable. -/
instance (a : V → Bool) (sel : ∀ j : Fin φ.length, Fin φ[j].length) :
    DecidablePred (InPack (φ := φ) a sel) :=
  fun ℓ => by cases ℓ <;> simp only [InPack] <;> infer_instance

/-- Two labels of the packing of an assignment that share a private port are equal. -/
theorem eq_of_good_mem {a : V → Bool} {sel : ∀ j : Fin φ.length, Fin φ[j].length}
    {ℓ ℓ' : BLabel φ} {q : BPort φ} (hg : InPack a sel ℓ) (hg' : InPack a sel ℓ') (hq : ℓ.Mem q)
    (hq' : ℓ'.Mem q) : ℓ = ℓ' := by
  cases ℓ with
  | var v b =>
    cases ℓ' with
    | var v' b' =>
      simp only [InPack] at hg hg'
      have hv : v = v' := by
        cases q with
        | var u => simp only [BLabel.Mem] at hq hq'; rw [← hq, ← hq']
        | clause j => simp only [BLabel.Mem] at hq
        | occ o => simp only [BLabel.Mem] at hq hq'; rw [← hq.1, ← hq'.1]
      subst hv hg hg'
      rfl
    | clause o' =>
      exfalso
      cases q with
      | var u => simp only [BLabel.Mem] at hq'
      | clause j => simp only [BLabel.Mem] at hq
      | occ o =>
        simp only [BLabel.Mem] at hq hq'
        subst hq'
        simp only [InPack] at hg hg'
        exact hq.2 (by rw [← hg'.1, hq.1, hg])
    | occ o' =>
      exfalso
      cases q with
      | var u => simp only [BLabel.Mem] at hq'
      | clause j => simp only [BLabel.Mem] at hq
      | occ o =>
        simp only [BLabel.Mem] at hq hq'
        subst hq'
        simp only [InPack] at hg hg'
        exact hq.2 (by rw [← hg'.1, hq.1, hg])
  | clause o =>
    cases ℓ' with
    | var v' b' =>
      exfalso
      cases q with
      | var u => simp only [BLabel.Mem] at hq
      | clause j => simp only [BLabel.Mem] at hq'
      | occ o'' =>
        simp only [BLabel.Mem] at hq hq'
        subst hq
        simp only [InPack] at hg hg'
        exact hq'.2 (by rw [← hg.1, hq'.1, hg'])
    | clause o' =>
      obtain ⟨j, k⟩ := o
      obtain ⟨j', k'⟩ := o'
      simp only [InPack] at hg hg'
      obtain ⟨-, hk⟩ := hg
      obtain ⟨-, hk'⟩ := hg'
      subst hk hk'
      cases q with
      | var u => simp only [BLabel.Mem] at hq
      | clause i => simp only [BLabel.Mem] at hq hq'; rw [← hq, ← hq']
      | occ o'' => simp only [BLabel.Mem] at hq hq'; rw [← hq, ← hq']
    | occ o' =>
      exfalso
      cases q with
      | var u => simp only [BLabel.Mem] at hq
      | clause j => simp only [BLabel.Mem] at hq'
      | occ o'' =>
        simp only [BLabel.Mem] at hq hq'
        subst hq hq'
        simp only [InPack] at hg hg'
        exact hg'.2 hg.2
  | occ o =>
    cases ℓ' with
    | var v' b' =>
      exfalso
      cases q with
      | var u => simp only [BLabel.Mem] at hq
      | clause j => simp only [BLabel.Mem] at hq
      | occ o'' =>
        simp only [BLabel.Mem] at hq hq'
        subst hq
        simp only [InPack] at hg hg'
        exact hq'.2 (by rw [← hg.1, hq'.1, hg'])
    | clause o' =>
      exfalso
      cases q with
      | var u => simp only [BLabel.Mem] at hq
      | clause j => simp only [BLabel.Mem] at hq
      | occ o'' =>
        simp only [BLabel.Mem] at hq hq'
        subst hq hq'
        simp only [InPack] at hg hg'
        exact hg.2 hg'.2
    | occ o' =>
      cases q with
      | var u => simp only [BLabel.Mem] at hq
      | clause j => simp only [BLabel.Mem] at hq
      | occ o'' => simp only [BLabel.Mem] at hq hq'; rw [← hq, ← hq']

/-- If `sel j` is a true occurrence of every clause `j`, every private port lies in a lesson of
the packing of `a`. -/
theorem exists_good_mem {a : V → Bool} {sel : ∀ j : Fin φ.length, Fin φ[j].length}
    (hsel : ∀ j, a (occLit ⟨j, sel j⟩).var = (occLit ⟨j, sel j⟩).pos) (q : BPort φ) :
    ∃ ℓ, InPack a sel ℓ ∧ ℓ.Mem q := by
  cases q with
  | var v => exact ⟨.var v (a v), rfl, rfl⟩
  | clause j => exact ⟨.clause ⟨j, sel j⟩, ⟨hsel j, rfl⟩, rfl⟩
  | occ o =>
    by_cases ht : a (occLit o).var = (occLit o).pos
    · by_cases hs : o.2 = sel o.1
      · exact ⟨.clause o, ⟨ht, hs⟩, rfl⟩
      · exact ⟨.occ o, ⟨ht, hs⟩, rfl⟩
    · refine ⟨.var (occLit o).var (a (occLit o).var), rfl, ?_⟩
      simp only [BLabel.Mem, true_and]
      exact fun h => ht h.symm

variable [DecidableEq V]

/-- Membership of a private port in a lesson is decidable. -/
instance (ℓ : BLabel φ) : DecidablePred ℓ.Mem :=
  fun q => by cases ℓ <;> cases q <;> simp only [BLabel.Mem] <;> infer_instance

end Block

section Placed

variable {n : ℕ} {W : Type*} {φ : CNF (Fin n ⊕ W)}

/-- The input port value carried by a label of a block over `Fin n ⊕ W`: the variable lesson
`(inl i, b)` carries `(i, b)`; no other lesson carries one. -/
def BLabel.input : BLabel φ → Option (Fin n × Bool)
  | .var (.inl i) b => some (i, b)
  | .var (.inr _) _ => none
  | .clause _ => none
  | .occ _ => none

/-- A label carries the input `(i, b)` iff it is the variable lesson `(inl i, b)`. -/
theorem BLabel.input_eq_some {ℓ : BLabel φ} {i : Fin n} {b : Bool} :
    ℓ.input = some (i, b) ↔ ℓ = .var (.inl i) b := by
  cases ℓ with
  | var v b' =>
    cases v with
    | inl i' => simp [BLabel.input, and_comm]
    | inr w => simp [BLabel.input]
  | clause o => simp [BLabel.input]
  | occ o => simp [BLabel.input]

variable [Fintype W] [DecidableEq W] {α : Type*} [DecidableEq α]
  (emb : BPort φ → α) (att : Fin n → Bool → α)

/-- The lesson named by a label, placed in the port type `α`: `emb` places the private ports of
the block, and `att i b` is the input port covered by the variable lesson `(inl i, b)`. -/
def lesson (ℓ : BLabel φ) : Finset α :=
  (univ.filter ℓ.Mem).image emb ∪ ℓ.input.toFinset.image fun ib => att ib.1 ib.2

/-- Membership in a placed lesson. -/
theorem mem_lesson {ℓ : BLabel φ} {p : α} :
    p ∈ lesson emb att ℓ ↔
      (∃ q, ℓ.Mem q ∧ emb q = p) ∨ ∃ i b, ℓ.input = some (i, b) ∧ att i b = p := by
  simp [lesson]

variable {emb att}

/-- A private port lies in a placed lesson iff it lies in the lesson. -/
theorem emb_mem_lesson (hemb : Function.Injective emb) (hea : ∀ q i b, emb q ≠ att i b)
    {ℓ : BLabel φ} {q : BPort φ} : emb q ∈ lesson emb att ℓ ↔ ℓ.Mem q := by
  rw [mem_lesson]
  constructor
  · rintro (⟨q', hq', he⟩ | ⟨i, b, -, he⟩)
    · rwa [← hemb he]
    · exact absurd he.symm (hea q i b)
  · exact fun h => Or.inl ⟨q, h, rfl⟩

/-- An input port lies in a placed lesson iff the lesson carries its value. -/
theorem att_mem_lesson (hea : ∀ q i b, emb q ≠ att i b)
    (hatt : ∀ i i' b b', att i b = att i' b' → i = i' ∧ b = b') {ℓ : BLabel φ} {i : Fin n}
    {b : Bool} : att i b ∈ lesson emb att ℓ ↔ ℓ.input = some (i, b) := by
  rw [mem_lesson]
  constructor
  · rintro (⟨q, -, he⟩ | ⟨i', b', h, he⟩)
    · exact absurd he (hea q i b)
    · obtain ⟨rfl, rfl⟩ := hatt _ _ _ _ he
      exact h
  · exact fun h => Or.inr ⟨i, b, h, rfl⟩

/-- **Block lemma, reading.** Let `P` be a packing (pairwise disjoint lessons) whose lessons cover
every private port of the block, and in which every lesson that meets a private port of the block
is a lesson of the block. Then some assignment `a` satisfies `φ`, and every variable lesson
`(v, a v)` is a lesson of `P`. The variable port of `v` is covered by a variable lesson `(v, b)`:
set `a v := b`. The port of a clause is covered by a clause lesson of an occurrence `o`; if the
literal of `o` were false under `a`, the variable lesson of its variable would also contain `o`
and meet the clause lesson. -/
theorem exists_sat_of_cover (hemb : Function.Injective emb) (hea : ∀ q i b, emb q ≠ att i b)
    {P : List (Finset α)} (hd : P.Pairwise Disjoint) (hcov : ∀ q, emb q ∈ bigU P)
    (hblock : ∀ L ∈ P, ∀ q, emb q ∈ L → ∃ ℓ, lesson emb att ℓ = L) :
    ∃ a : Fin n ⊕ W → Bool, Satisfies φ a ∧ ∀ v, lesson emb att (.var v (a v)) ∈ P := by
  have hlab : ∀ q, ∃ ℓ : BLabel φ, ℓ.Mem q ∧ lesson emb att ℓ ∈ P := by
    intro q
    obtain ⟨L, hL, hqL⟩ := mem_bigU.1 (hcov q)
    obtain ⟨ℓ, rfl⟩ := hblock L hL q hqL
    exact ⟨ℓ, (emb_mem_lesson hemb hea).1 hqL, hL⟩
  have hvar : ∀ v, ∃ b, lesson emb att (.var v b) ∈ P := by
    intro v
    obtain ⟨ℓ, hm, hP⟩ := hlab (.var v)
    cases ℓ with
    | var v' b =>
      simp only [BLabel.Mem] at hm
      subst hm
      exact ⟨b, hP⟩
    | clause o => simp only [BLabel.Mem] at hm
    | occ o => simp only [BLabel.Mem] at hm
  choose a ha using hvar
  refine ⟨a, fun C hC => ?_, ha⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hC
  obtain ⟨ℓ, hm, hP⟩ := hlab (.clause ⟨j, hj⟩)
  cases ℓ with
  | var v b => simp only [BLabel.Mem] at hm
  | occ o => simp only [BLabel.Mem] at hm
  | clause o =>
    simp only [BLabel.Mem] at hm
    obtain ⟨j', k⟩ := o
    simp only [Fin.ext_iff] at hm
    subst hm
    refine ⟨occLit ⟨j', k⟩, List.getElem_mem _, ?_⟩
    by_contra hne
    have h1 : emb (.occ ⟨j', k⟩) ∈ lesson emb att (.clause ⟨j', k⟩) :=
      (emb_mem_lesson hemb hea).2 rfl
    have h2 : emb (.occ ⟨j', k⟩) ∈
        lesson emb att (.var (occLit ⟨j', k⟩).var (a (occLit ⟨j', k⟩).var)) :=
      (emb_mem_lesson hemb hea).2 ⟨rfl, fun h => hne h.symm⟩
    have heq : lesson emb att (.clause ⟨j', k⟩) =
        lesson emb att (.var (occLit ⟨j', k⟩).var (a (occLit ⟨j', k⟩).var)) := by
      by_contra hne'
      exact Finset.disjoint_left.1 (hd.forall hP (ha _) hne') h1 h2
    have h3 : emb (.clause j') ∈ lesson emb att (.clause ⟨j', k⟩) :=
      (emb_mem_lesson hemb hea).2 rfl
    rw [heq, emb_mem_lesson hemb hea] at h3
    simp only [BLabel.Mem] at h3

/-- **Block lemma, writing.** A satisfying assignment `a` of `φ` gives a packing `P` (without
repetition) of lessons of the block whose union is all private ports of the block and the input
ports `att i (a (inl i))`. The packing: the variable lessons `(v, a v)`, one clause lesson per
clause at a true occurrence, and the singletons of the other true occurrences. -/
theorem exists_packing_of_sat (hemb : Function.Injective emb) (hea : ∀ q i b, emb q ≠ att i b)
    (hatt : ∀ i i' b b', att i b = att i' b' → i = i' ∧ b = b') {a : Fin n ⊕ W → Bool}
    (h : Satisfies φ a) :
    ∃ P : List (Finset α), P.Nodup ∧ (∀ L ∈ P, ∃ ℓ, lesson emb att ℓ = L) ∧
      P.Pairwise Disjoint ∧ bigU P = univ.image emb ∪ univ.image fun i => att i (a (.inl i)) := by
  have hsel : ∀ j : Fin φ.length, ∃ k : Fin φ[j].length,
      a (occLit ⟨j, k⟩).var = (occLit ⟨j, k⟩).pos := by
    intro j
    obtain ⟨l, hl, hal⟩ := h _ (List.getElem_mem j.2)
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hl
    exact ⟨⟨k, hk⟩, hal⟩
  choose sel hsel using hsel
  have hdisj : ∀ ℓ ℓ' : BLabel φ, InPack a sel ℓ → InPack a sel ℓ' → ℓ ≠ ℓ' →
      Disjoint (lesson emb att ℓ) (lesson emb att ℓ') := by
    intro ℓ ℓ' hg hg' hne
    rw [Finset.disjoint_left]
    intro p hp hp'
    rw [mem_lesson] at hp hp'
    rcases hp with ⟨q, hq, rfl⟩ | ⟨i, b, hi, rfl⟩
    · rcases hp' with ⟨q', hq', he⟩ | ⟨i', b', -, he⟩
      · rw [hemb he] at hq'
        exact hne (eq_of_good_mem hg hg' hq hq')
      · exact hea q i' b' he.symm
    · rcases hp' with ⟨q', -, he⟩ | ⟨i', b', hi', he⟩
      · exact hea q' i b he
      · obtain ⟨rfl, rfl⟩ := hatt _ _ _ _ he
        rw [BLabel.input_eq_some] at hi hi'
        exact hne (hi.trans hi'.symm)
  refine ⟨((univ.filter (InPack a sel)).image (lesson emb att)).toList, Finset.nodup_toList _,
    fun L hL => ?_, (Finset.nodup_toList _).pairwise_of_forall_ne fun L hL L' hL' hne => ?_, ?_⟩
  · obtain ⟨ℓ, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_toList.1 hL)
    exact ⟨ℓ, rfl⟩
  · obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.1 (Finset.mem_toList.1 hL)
    obtain ⟨ℓ', hℓ', rfl⟩ := Finset.mem_image.1 (Finset.mem_toList.1 hL')
    exact hdisj ℓ ℓ' (Finset.mem_filter.1 hℓ).2 (Finset.mem_filter.1 hℓ').2
      fun he => hne (by rw [he])
  · ext p
    simp only [mem_bigU, Finset.mem_toList, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_union]
    constructor
    · rintro ⟨L, ⟨ℓ, hg, rfl⟩, hp⟩
      rcases (mem_lesson emb att).1 hp with ⟨q, -, rfl⟩ | ⟨i, b, hi, rfl⟩
      · exact Or.inl ⟨q, rfl⟩
      · rw [BLabel.input_eq_some] at hi
        subst hi
        simp only [InPack] at hg
        exact Or.inr ⟨i, by rw [hg]⟩
    · rintro (⟨q, rfl⟩ | ⟨i, rfl⟩)
      · obtain ⟨ℓ, hg, hm⟩ := exists_good_mem hsel q
        exact ⟨_, ⟨ℓ, hg, rfl⟩, (mem_lesson emb att).2 (Or.inl ⟨q, hm, rfl⟩)⟩
      · exact ⟨_, ⟨.var (.inl i) (a (.inl i)), rfl, rfl⟩,
          (mem_lesson emb att).2 (Or.inr ⟨i, _, rfl, rfl⟩)⟩

end Placed

/-! ## The universal curriculum of a pair -/

/-- The ports of the universal curriculum of the pair `(φU, φV)`: the shared input ports
`p_i^b`, the private ports of block U and the private ports of block V. -/
inductive Port {n : ℕ} {WU WV : Type*} (φU : CNF (Fin n ⊕ WU)) (φV : CNF (Fin n ⊕ WV))
  /-- The shared input port `p_i^b`. -/
  | inp (i : Fin n) (b : Bool)
  /-- A private port of block U. -/
  | u (q : BPort φU)
  /-- A private port of block V. -/
  | v (q : BPort φV)
  deriving DecidableEq, Fintype

section Pair

variable {n : ℕ} {WU WV : Type*} {φU : CNF (Fin n ⊕ WU)} {φV : CNF (Fin n ⊕ WV)}

/-- Block U is placed injectively. -/
theorem u_injective : Function.Injective (Port.u : BPort φU → Port φU φV) :=
  fun _ _ h => Port.u.inj h

/-- Block V is placed injectively. -/
theorem v_injective : Function.Injective (Port.v : BPort φV → Port φU φV) :=
  fun _ _ h => Port.v.inj h

/-- The private ports of block U are not input ports. -/
theorem u_ne_inp (q : BPort φU) (i : Fin n) (b : Bool) :
    (Port.u q : Port φU φV) ≠ Port.inp i b := by
  simp

/-- The private ports of block V are not input ports. -/
theorem v_ne_inp (q : BPort φV) (i : Fin n) (b : Bool) :
    (Port.v q : Port φU φV) ≠ Port.inp i (!b) := by
  simp

/-- The input attachment of block U, `(i, b) ↦ p_i^b`, is injective. -/
theorem inp_inj (i i' : Fin n) (b b' : Bool) :
    (Port.inp i b : Port φU φV) = Port.inp i' b' → i = i' ∧ b = b' :=
  fun h => Port.inp.inj h

/-- The input attachment of block V, `(i, b) ↦ p_i^{¬b}`, is injective. -/
theorem inp_not_inj (i i' : Fin n) (b b' : Bool) :
    (Port.inp i (!b) : Port φU φV) = Port.inp i' (!b') → i = i' ∧ b = b' := by
  intro h
  obtain ⟨hi, hb⟩ := Port.inp.inj h
  exact ⟨hi, by simpa using hb⟩

variable [Fintype WU] [DecidableEq WU] [DecidableEq WV]

variable (φU φV) in
/-- **The state of the input `x`**: all private ports of block U and the input ports `p_i^{x_i}`. -/
def state (x : Fin n → Bool) : Finset (Port φU φV) :=
  univ.image Port.u ∪ univ.image fun i => Port.inp i (x i)

/-- A private port of block U lies in every state. -/
@[simp] theorem u_mem_state (x : Fin n → Bool) (q : BPort φU) :
    (Port.u q : Port φU φV) ∈ state φU φV x := by
  simp [state]

/-- A private port of block V lies in no state. -/
@[simp] theorem v_not_mem_state (x : Fin n → Bool) (q : BPort φV) :
    (Port.v q : Port φU φV) ∉ state φU φV x := by
  simp [state]

/-- The input port `p_i^b` lies in the state of `x` iff `x_i = b`. -/
@[simp] theorem inp_mem_state (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    (Port.inp i b : Port φU φV) ∈ state φU φV x ↔ x i = b := by
  simp [state]

/-- **The state is a literal projection of the input.** For every port `p`, membership
`p ∈ state x` is constantly true, constantly false, `x_i` or `¬x_i` for some `i`. -/
theorem state_literal_projection (p : Port φU φV) :
    (∀ x, p ∈ state φU φV x) ∨ (∀ x, p ∉ state φU φV x) ∨
      ∃ i, (∀ x, p ∈ state φU φV x ↔ x i = true) ∨ (∀ x, p ∈ state φU φV x ↔ x i = false) := by
  cases p with
  | inp i b => exact Or.inr (Or.inr ⟨i, by cases b <;> simp⟩)
  | u q => exact Or.inl fun x => u_mem_state x q
  | v q => exact Or.inr (Or.inl fun x => v_not_mem_state x q)

variable (φU φV) in
/-- The lessons of block U: the input lesson `(i, b)` covers the input port `p_i^b`. -/
def lessonU (ℓ : BLabel φU) : Finset (Port φU φV) :=
  lesson Port.u Port.inp ℓ

variable [Fintype WV]

variable (φU φV) in
/-- The lessons of block V: the input lesson `(i, b)` covers the input port `p_i^{¬b}`. -/
def lessonV (ℓ : BLabel φV) : Finset (Port φU φV) :=
  lesson Port.v (fun i b => Port.inp i (!b)) ℓ

variable (φU φV) in
/-- **The universal curriculum** of the pair `(φU, φV)`: the lessons of block U and those of
block V. It depends only on `φU` and `φV`. -/
noncomputable def curriculum : List (Finset (Port φU φV)) :=
  (univ.image (lessonU φU φV)).toList ++ (univ.image (lessonV φU φV)).toList

/-- The complement of the state of `x`: all private ports of block V and the input ports
`p_i^{¬x_i}`. -/
theorem compl_state (x : Fin n → Bool) :
    univ \ state φU φV x = univ.image Port.v ∪ univ.image fun i => Port.inp i (!x i) := by
  ext p
  cases p with
  | inp i b => cases b <;> cases h : x i <;> simp [h]
  | u q => simp
  | v q => simp

/-- Membership in the universal curriculum. -/
theorem mem_curriculum {L : Finset (Port φU φV)} :
    L ∈ curriculum φU φV ↔ (∃ ℓ, lessonU φU φV ℓ = L) ∨ ∃ ℓ, lessonV φU φV ℓ = L := by
  simp [curriculum]

/-- A lesson of the curriculum that contains a private port of block U is a lesson of block U. -/
theorem block_U {L : Finset (Port φU φV)} (hL : L ∈ curriculum φU φV) {q : BPort φU}
    (hq : Port.u q ∈ L) : ∃ ℓ, lessonU φU φV ℓ = L := by
  rcases mem_curriculum.1 hL with h | ⟨ℓ, rfl⟩
  · exact h
  · simp [lessonV, lesson] at hq

/-- A lesson of the curriculum that contains a private port of block V is a lesson of block V. -/
theorem block_V {L : Finset (Port φU φV)} (hL : L ∈ curriculum φU φV) {q : BPort φV}
    (hq : Port.v q ∈ L) : ∃ ℓ, lessonV φU φV ℓ = L := by
  rcases mem_curriculum.1 hL with ⟨ℓ, rfl⟩ | h
  · simp [lessonU, lesson] at hq
  · exact h

/-- **Theorem 1.** The state of `x` is a packing union of the universal curriculum iff `x`
extends to a satisfying assignment of `φU`. -/
theorem state_mem_arrowA_iff (φU : CNF (Fin n ⊕ WU)) (φV : CNF (Fin n ⊕ WV)) (x : Fin n → Bool) :
    state φU φV x ∈ arrowA (curriculum φU φV) ↔ ∃ w : WU → Bool, Satisfies φU (Sum.elim x w) := by
  constructor
  · rintro ⟨P, hP, hd, hU⟩
    obtain ⟨a, ha, hva⟩ := exists_sat_of_cover u_injective u_ne_inp hd
      (fun q => by rw [hU]; exact u_mem_state x q)
      fun L hL q hq => block_U (hP.subset hL) hq
    have hx : ∀ i, a (.inl i) = x i := fun i => by
      have h := subset_bigU (hva (.inl i)) ((att_mem_lesson u_ne_inp inp_inj).2 rfl)
      rw [hU, inp_mem_state] at h
      exact h.symm
    refine ⟨fun w => a (.inr w), ?_⟩
    have he : Sum.elim x (fun w => a (.inr w)) = a := by
      funext v
      cases v with
      | inl i => exact (hx i).symm
      | inr w => rfl
    rw [he]
    exact ha
  · rintro ⟨w, hw⟩
    obtain ⟨P, hnd, hl, hd, hU⟩ :=
      exists_packing_of_sat (u_injective (φV := φV)) u_ne_inp inp_inj hw
    refine ⟨P, List.subperm_of_subset hnd fun L hL => ?_, hd, ?_⟩
    · obtain ⟨ℓ, rfl⟩ := hl L hL
      exact mem_curriculum.2 (Or.inl ⟨ℓ, rfl⟩)
    · rw [hU]
      rfl

/-- **Theorem 2.** The state of `x` is the complement of a packing union of the universal
curriculum iff `x` extends to a satisfying assignment of `φV`. -/
theorem state_mem_arrowB_iff (φU : CNF (Fin n ⊕ WU)) (φV : CNF (Fin n ⊕ WV)) (x : Fin n → Bool) :
    state φU φV x ∈ arrowB (curriculum φU φV) ↔ ∃ w' : WV → Bool, Satisfies φV (Sum.elim x w') := by
  show univ \ state φU φV x ∈ arrowA (curriculum φU φV) ↔ _
  constructor
  · rintro ⟨P, hP, hd, hU⟩
    obtain ⟨a, ha, hva⟩ := exists_sat_of_cover v_injective v_ne_inp hd
      (fun q => by rw [hU, Finset.mem_sdiff]; exact ⟨Finset.mem_univ _, v_not_mem_state x q⟩)
      fun L hL q hq => block_V (hP.subset hL) hq
    have hx : ∀ i, a (.inl i) = x i := fun i => by
      have h := subset_bigU (hva (.inl i)) ((att_mem_lesson v_ne_inp inp_not_inj).2 rfl)
      rw [hU, Finset.mem_sdiff, inp_mem_state] at h
      revert h
      cases a (.inl i) <;> cases x i <;> simp
    refine ⟨fun w => a (.inr w), ?_⟩
    have he : Sum.elim x (fun w => a (.inr w)) = a := by
      funext v
      cases v with
      | inl i => exact (hx i).symm
      | inr w => rfl
    rw [he]
    exact ha
  · rintro ⟨w, hw⟩
    obtain ⟨P, hnd, hl, hd, hU⟩ :=
      exists_packing_of_sat (v_injective (φU := φU)) v_ne_inp inp_not_inj hw
    refine ⟨P, List.subperm_of_subset hnd fun L hL => ?_, hd, ?_⟩
    · obtain ⟨ℓ, rfl⟩ := hl L hL
      exact mem_curriculum.2 (Or.inr ⟨ℓ, rfl⟩)
    · rw [hU, compl_state]
      rfl

/-- **Theorem 2, complement form.** The complement of the state of `x` is a packing union of the
universal curriculum iff `x` extends to a satisfying assignment of `φV`. -/
theorem compl_state_mem_arrowA_iff (φU : CNF (Fin n ⊕ WU)) (φV : CNF (Fin n ⊕ WV))
    (x : Fin n → Bool) :
    univ \ state φU φV x ∈ arrowA (curriculum φU φV) ↔
      ∃ w' : WV → Bool, Satisfies φV (Sum.elim x w') :=
  state_mem_arrowB_iff φU φV x

/-- **Theorem 3.** The universal curriculum has an exact cover of all ports iff some input `x`
extends both to a satisfying assignment of `φU` and to one of `φV`. In an exact cover, block U
and block V each give a satisfying assignment, with input values `b_i` and `b'_i`; the lessons
carrying them cover `p_i^{b_i}` and `p_i^{¬b'_i}`, which must differ, so `b'_i = b_i`. -/
theorem exists_exactCover_iff (φU : CNF (Fin n ⊕ WU)) (φV : CNF (Fin n ⊕ WV)) :
    (∃ P, ExactCover (curriculum φU φV) univ P) ↔
      ∃ x : Fin n → Bool, (∃ w : WU → Bool, Satisfies φU (Sum.elim x w)) ∧
        ∃ w' : WV → Bool, Satisfies φV (Sum.elim x w') := by
  constructor
  · rintro ⟨P, hP, hd, hU⟩
    have hcov : ∀ p, p ∈ bigU P := fun p => hU ▸ Finset.mem_univ p
    obtain ⟨aU, haU, hvU⟩ := exists_sat_of_cover u_injective u_ne_inp hd (fun q => hcov _)
      fun L hL q hq => block_U (hP.subset hL) hq
    obtain ⟨aV, haV, hvV⟩ := exists_sat_of_cover v_injective v_ne_inp hd (fun q => hcov _)
      fun L hL q hq => block_V (hP.subset hL) hq
    have hagree : ∀ i, aV (.inl i) = aU (.inl i) := by
      intro i
      by_contra hne
      have hb : (!aV (.inl i)) = aU (.inl i) := by
        revert hne
        cases aV (.inl i) <;> cases aU (.inl i) <;> simp
      have h1 : (Port.inp i (aU (.inl i)) : Port φU φV) ∈
          lessonU φU φV (.var (.inl i) (aU (.inl i))) :=
        (att_mem_lesson u_ne_inp inp_inj).2 rfl
      have h2 : (Port.inp i (aU (.inl i)) : Port φU φV) ∈
          lessonV φU φV (.var (.inl i) (aV (.inl i))) := by
        rw [← hb]
        exact (att_mem_lesson v_ne_inp inp_not_inj).2 rfl
      have heq : lessonU φU φV (.var (.inl i) (aU (.inl i))) =
          lessonV φU φV (.var (.inl i) (aV (.inl i))) := by
        by_contra hne'
        exact Finset.disjoint_left.1 (hd.forall (hvU _) (hvV _) hne') h1 h2
      have h3 : (Port.u (.var (.inl i)) : Port φU φV) ∈
          lessonU φU φV (.var (.inl i) (aU (.inl i))) :=
        (emb_mem_lesson u_injective u_ne_inp).2 rfl
      rw [heq] at h3
      simp [lessonV, lesson] at h3
    refine ⟨fun i => aU (.inl i), ⟨fun w => aU (.inr w), ?_⟩, ⟨fun w => aV (.inr w), ?_⟩⟩
    · have he : Sum.elim (fun i => aU (.inl i)) (fun w => aU (.inr w)) = aU := by
        funext v
        cases v <;> rfl
      rw [he]
      exact haU
    · have he : Sum.elim (fun i => aU (.inl i)) (fun w => aV (.inr w)) = aV := by
        funext v
        cases v with
        | inl i => exact (hagree i).symm
        | inr w => rfl
      rw [he]
      exact haV
  · rintro ⟨x, hU, hV⟩
    exact (arrow_inter_nonempty_iff _).1
      ⟨state φU φV x, (state_mem_arrowA_iff φU φV x).2 hU, (state_mem_arrowB_iff φU φV x).2 hV⟩

/-- **Theorem 3, disjoint case.** If no input has both a `φU`-witness and a `φV`-witness, the
universal curriculum has no exact cover of all ports. -/
theorem no_exactCover_of_disjoint (φU : CNF (Fin n ⊕ WU)) (φV : CNF (Fin n ⊕ WV))
    (h : ¬ ∃ x : Fin n → Bool, (∃ w : WU → Bool, Satisfies φU (Sum.elim x w)) ∧
      ∃ w' : WV → Bool, Satisfies φV (Sum.elim x w')) :
    ¬ ∃ P, ExactCover (curriculum φU φV) univ P :=
  fun hP => h ((exists_exactCover_iff φU φV).1 hP)

/-- **Theorem 3, the pair.** If no input has both witnesses, the arrow-of-time pair of the
universal curriculum is disjoint (`arrow_disjoint_iff` of `ArrowPair.lean`). -/
theorem arrow_inter_eq_empty_of_disjoint (φU : CNF (Fin n ⊕ WU)) (φV : CNF (Fin n ⊕ WV))
    (h : ¬ ∃ x : Fin n → Bool, (∃ w : WU → Bool, Satisfies φU (Sum.elim x w)) ∧
      ∃ w' : WV → Bool, Satisfies φV (Sum.elim x w')) :
    arrowA (curriculum φU φV) ∩ arrowB (curriculum φU φV) = ∅ :=
  Set.disjoint_iff_inter_eq_empty.1 ((arrow_disjoint_iff _).2 (no_exactCover_of_disjoint φU φV h))

/-- The arrow-of-time pair of the universal curriculum is disjoint iff the two projections are. -/
theorem arrow_disjoint_iff_sol (φU : CNF (Fin n ⊕ WU)) (φV : CNF (Fin n ⊕ WV)) :
    Disjoint (arrowA (curriculum φU φV)) (arrowB (curriculum φU φV)) ↔
      Disjoint (Sol φU) (Sol φV) := by
  rw [arrow_disjoint_iff, exists_exactCover_iff, Set.disjoint_left]
  constructor
  · exact fun h x hU hV => h ⟨x, hU, hV⟩
  · exact fun h ⟨x, hU, hV⟩ => h hU hV

/-- **Corollary (separators read the projection).** If the projections `Sol φU` and `Sol φV` are
disjoint, every set `S` of states with `arrowA C ⊆ S` and `S ∩ arrowB C = ∅` decides, on the
states of the inputs `x ∈ Sol φU ∪ Sol φV`, whether `x ∈ Sol φU`. -/
theorem separator_reads (φU : CNF (Fin n ⊕ WU)) (φV : CNF (Fin n ⊕ WV))
    (hUV : Disjoint (Sol φU) (Sol φV)) {S : Set (Finset (Port φU φV))}
    (hA : arrowA (curriculum φU φV) ⊆ S) (hB : S ∩ arrowB (curriculum φU φV) = ∅)
    {x : Fin n → Bool} (hx : x ∈ Sol φU ∪ Sol φV) : state φU φV x ∈ S ↔ x ∈ Sol φU := by
  rcases hx with hx | hx
  · exact ⟨fun _ => hx, fun _ => hA ((state_mem_arrowA_iff φU φV x).2 hx)⟩
  · have hnS : state φU φV x ∉ S := fun hS => by
      have h : state φU φV x ∈ S ∩ arrowB (curriculum φU φV) :=
        ⟨hS, (state_mem_arrowB_iff φU φV x).2 hx⟩
      rw [hB] at h
      exact h
    exact ⟨fun hS => absurd hS hnS, fun hU => absurd hx (Set.disjoint_left.1 hUV hU)⟩

/-- For an injective `f`, the inputs whose preimage has bit `i` equal to `1` and those whose
preimage has bit `i` equal to `0` form disjoint sets. -/
theorem disjoint_bit_preimages {m : ℕ} {f : (Fin m → Bool) → (Fin n → Bool)}
    (hf : Function.Injective f) (i : Fin m) :
    Disjoint {y | ∃ z, f z = y ∧ z i = true} {y | ∃ z, f z = y ∧ z i = false} := by
  rw [Set.disjoint_left]
  rintro y ⟨z, rfl, hz⟩ ⟨z', he, hz'⟩
  rw [hf he, hz] at hz'
  exact Bool.noConfusion hz'

/-- **Corollary (bit extraction).** Let `f` be injective, and let `φU`, `φV` have the projections
`{y | ∃ z, f z = y ∧ z_i = 1}` and `{y | ∃ z, f z = y ∧ z_i = 0}`. Then every separator `S` of the
arrow-of-time pair of the universal curriculum recovers bit `i` of `z` from the state of `f z`. -/
theorem separator_extracts_bit (φU : CNF (Fin n ⊕ WU)) (φV : CNF (Fin n ⊕ WV)) {m : ℕ}
    {f : (Fin m → Bool) → (Fin n → Bool)} (hf : Function.Injective f) (i : Fin m)
    (hU : Sol φU = {y | ∃ z, f z = y ∧ z i = true})
    (hV : Sol φV = {y | ∃ z, f z = y ∧ z i = false}) {S : Set (Finset (Port φU φV))}
    (hA : arrowA (curriculum φU φV) ⊆ S) (hB : S ∩ arrowB (curriculum φU φV) = ∅)
    (z : Fin m → Bool) : state φU φV (f z) ∈ S ↔ z i = true := by
  have hUV : Disjoint (Sol φU) (Sol φV) := by
    rw [hU, hV]
    exact disjoint_bit_preimages hf i
  have hz : f z ∈ Sol φU ∪ Sol φV := by
    rw [hU, hV]
    cases h : z i
    · exact Or.inr ⟨z, rfl, h⟩
    · exact Or.inl ⟨z, rfl, h⟩
  rw [separator_reads φU φV hUV hA hB hz, hU]
  constructor
  · rintro ⟨z', he, hz'⟩
    rwa [← hf he]
  · exact fun h => ⟨z, rfl, h⟩

end Pair

end UniversalPair
