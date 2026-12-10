import PinnedSplit
import LessonSwitch

/-! # Cut transitions: the cut map when constraints cross the cut

This file machine-checks the transition lemmas for the cut map `Φ_J` of `PinnedSplit.lean`
(Corollary 2.2(1) of `last-gate/CIRCUIT-RUNGS.md`): the normal form of `Φ_J` (T1), its change
when one constraint crosses the cut (T2), the lived block (T3), the fusion of two cuts (T5), the
commutation of separators with the lessons of a block (C2) and the freedom of separators on the
neutral states (C3). On paper they are proved and checked numerically on tens of thousands
of cases; here they are proved from the definitions of `PinnedSplit.lean`, with
`separator_family` of `LessonSwitch.lean` for C2.

Setting. As in `PinnedSplit.lean` (namespace `PinnedSplit`): `G` is a finite group,
`W : Fin m → Fin 3 → Fin n` the scopes, `b : Fin m → G` the right-hand side, `C_b =
curriculum W b`, `A_C = arrowA C_b`, `B_C = arrowB C_b`, `∂J = boundary W J` and
`Φ_J = cutMap W J`, `Φ_J(y) = w(J, ∂J, y, II)` for `y : ∂J → G`. A full assignment is
`z : Fin n → G`, and `res W J z = z|_{∂J}`. `K(j, z) = conLesson W z j` is the lesson
`Con(j, z ∘ W j)`, `varLesson W z v` the lesson `Var(v, z_v)`.
`interiorVars W J = vars(J) \ ∂J` (`int J`). For `j ∉ J` put `J' = J ∪ {j}`;
`closedBy W J j = scope(j) \ ∂J'` is the set `A` of the variables closed by `j`, and
`block W J j z` the family `{K(j, z)} ∪ {Var(v, z_v) : v ∈ A}`. `privateVars W j`: the variables
of the scope of `j` that lie in no other constraint. `fusedVars W J₁ J₂ = (∂J₁ ∪ ∂J₂) \
∂(J₁ ∪ J₂)`. A separator is any `D : Finset (Port m G) → Bool` that is `false` on `A_C` and
`true` on `B_C` (`PinnedSplit.IsSeparator`), and `f_J = D ∘ Φ_J`.

Main results
1. T1, normal form. `cutMap_eq_biUnion` : `Φ_J(z|_{∂J}) = ⋃_{j ∈ J} K(j, z) ∪
   ⋃_{v ∈ int J} Var(v, z_v)`. The lessons are pairwise disjoint for every `z`, whether or not
   they are lessons of `C_b` (`pairwiseDisjoint_conLesson`, `pairwiseDisjoint_varLesson`,
   `disjoint_cutMap_parts`). `res_extendPins` : every `y : ∂J → G` is a restriction.
2. T2, transition. `cutMap_insert` : for `j ∉ J` and every `z`,
   `Φ_{J'}(z|_{∂J'}) = Φ_J(z|_{∂J}) ∪ K(j, z) ∪ ⋃_{v ∈ A} Var(v, z_v)`, with the three
   disjointness lemmas `disjoint_cutMap_conLesson`, `disjoint_cutMap_closedBy`,
   `disjoint_conLesson_closedBy`. Block form: `cutMap_insert_block`, `disjoint_cutMap_block`; the
   difference: `cutMap_insert_sdiff`. Bookkeeping: `interiorVars_insert` (`int J' = int J ∪ A`,
   disjoint by `disjoint_interiorVars_closedBy`), `boundary_insert` (`∂J' = (∂J \ A) ∪ N`, `N` the
   new boundary variables), `boundary_sdiff_subset_closedBy` (`A_∂ = ∂J \ ∂J' ⊆ A`).
   Compatibility: `cutMap_subset_cutMap_iff` : `Φ_J(y) ⊆ Φ_{J'}(y')` iff `J ⊆ J'` and `y`, `y'`
   agree on `∂J ∩ ∂J'`, for all cuts and all boundary values; `cutMap_subset_cutMap_insert_iff`
   for `J' = J ∪ {j}`.
3. T3, the lived block. (a) `block_valid` : if `z ⊨ j` (`Sat W b z j`), the block of `j` is a
   pairwise disjoint family of lessons of `C_b`, the hypothesis shape of
   `LessonSwitch.separator_family`. (b) `cutMap_insert_sdiff_mem_arrowA_iff` : for `j ∉ J`,
   `Φ_{J'}(z|_{∂J'}) \ Φ_J(z|_{∂J}) ∈ A_C` iff some `z'` that agrees with `z` off the private
   variables of `j` satisfies `j`. Behind (b): `blockUnion_eq_of_eqOn` (the block union does not
   see the private variables) and `privateVars_subset_closedBy`.
4. T5, fusion. `cutMap_union` : `Φ_{J₁ ∪ J₂}(z|_{∂(J₁ ∪ J₂)}) = Φ_{J₁}(z|_{∂J₁}) ∪
   Φ_{J₂}(z|_{∂J₂}) ∪ ⋃_{v ∈ fusedVars W J₁ J₂} Var(v, z_v)` (through `interiorVars_union`); for
   disjoint `J₁`, `J₂` the pieces are pairwise disjoint (`disjoint_cutMap_cutMap`,
   `disjoint_cutMap_fusedVars_left`, `disjoint_cutMap_fusedVars_right`).
5. C2, lesson commutation. `sep_cutMap_insert` : for a separator `D`, `j ∉ J` and `z ⊨ j`, if
   `Φ_J(z|_{∂J}) ∈ A_C` or `Φ_{J'}(z|_{∂J'}) ∈ B_C`, then `f_J(z|_{∂J}) = f_{J'}(z|_{∂J'})`.
   `sep_cutMap_insert_of_cutU`, `sep_cutMap_insert_of_cutV` : the same under `z|_{∂J} ∈ U_J`,
   resp. `z|_{∂J'} ∈ V_{J'}`. Behind it: `separator_block` (`separator_family` with `T = F`, for
   a state `x` disjoint from the union `U` of the block, with `x ∈ arrowA c` or
   `x ∪ U ∈ arrowB c` in place of the residual hypotheses, which `mem_arrowA_filter` supplies),
   and `isSeparator_lessonSwitch` (from the orientation of `PinnedSplit.lean` to that of
   `LessonSwitch.lean`).
6. C3, freedom. `eq_of_cutMap_eq`, `cutMap_injective`, `cutMap_sigma_injective` :
   `(J, y) ↦ Φ_J(y)` is injective (`J` is read off the ports `c_j`, `y` off the cells).
   `disjoint_arrowA_arrowB` : for unsatisfiable `b`, `A_C ∩ B_C = ∅`.
   `exists_separator_eqOn_neutral`, `exists_separator_cutMap` : for unsatisfiable `b`, any values
   on the neutral states (in neither `A_C` nor `B_C`), in particular any values on the neutral cut
   states `Φ_J(y)`, indexed by `(J, y)`, are taken by some separator. `exists_separator_ne` : two
   distinct neutral cut states are told apart by some separator.

Comparison with the statements on paper
- Hypotheses on `G`: T1, T2, T3, T5 and C2 hold for every finite group (C2 uses only
  `Φ_J(U_J) ⊆ A_C` and `Φ_J(V_J) ⊆ B_C`, `cutMap_mem_arrowA`, `cutMap_mem_arrowB`). T3(b) is proved
  without `[Nontrivial G]`, and C3 without `|G| ≥ 2`: only the unsatisfiability of `b` is used.
- T1 is proved by computing the cells of `Φ_J(z|_{∂J})`, not by reusing the identity `hS` of
  `state_mem_arrowA_of_pinSat`, which is a local step of that proof and is not exported. As noted
  on paper, no satisfiability enters.
- Compatibility is proved for arbitrary `J`, `J'` and arbitrary boundary values, with `J ⊆ J'` as
  part of the equivalence; for `J' = J ∪ {j}` it is exactly the statement on paper.
- T3(a) is stated for the family `block W J j z : Finset (Finset (Port m G))`. Two lessons
  `Var(v, z_v)` can coincide as sets (both empty when `|G| = 1`), and the family then has fewer
  members; its union is the same (`biUnion_block`), and distinct members are disjoint.
- T3(b): "the private variables of `j`" is read as the variables of the scope of `j` that lie in
  no other constraint (`privateVars`); a re-choice `z'` must agree with `z` everywhere else.
- T5 is an identity for all `J₁`, `J₂`; disjointness of `J₁`, `J₂` is used only for the
  disjointness of the pieces. T2 is the case `J₂ = {j}` of T5 on paper; here both are proved
  from T1.
- C2 is stated for one step `J' = J ∪ {j}`, `j ∉ J`, as stated on paper. The residual hypotheses of
  `separator_family` are derived, not assumed: a packing union disjoint from the block is a
  packing union of the residual curriculum, and the complement of `Φ_{J'}(z|_{∂J'})` is disjoint
  from the block.
- C3: the conclusion "C2 is the strongest relation shared by all separators" is a statement about
  all relations; it is formalised as `exists_separator_cutMap` and `exists_separator_ne`. The
  hypothesis of C2 puts one of the two states in `A_C` or in `B_C`, where every separator has a
  forced value; on pairs of neutral cut states no relation is shared.

Not formalised
- The numerical checks. Circuit size and depth: as in `PinnedSplit.lean`, a separator is an
  arbitrary Boolean function.
- C2 for several constraints at once (a fusion `J₁ ∪ J₂` in place of `J ∪ {j}`), and the
  characterisation of `Φ_{J'}(z|_{∂J'}) \ Φ_J(z|_{∂J})` for a fusion of two arbitrary cuts.
-/

namespace CutTransition

open Finset M2 GadgetCurriculum PinnedSplit

/-! ## Variables of a cut -/

section Vars

variable {n m : ℕ} {W : Fin m → Fin 3 → Fin n}

/-- `int(J) = vars(J) \ ∂J`: the variables that lie in a constraint of `J` and in no constraint
of `Jᶜ`. -/
def interiorVars (W : Fin m → Fin 3 → Fin n) (J : Finset (Fin m)) : Finset (Fin n) :=
  vars W J \ boundary W J

/-- The variables closed by `j` (for `j ∉ J`): the scope of `j` minus `∂(J ∪ {j})`. -/
def closedBy (W : Fin m → Fin 3 → Fin n) (J : Finset (Fin m)) (j : Fin m) : Finset (Fin n) :=
  univ.image (W j) \ boundary W (insert j J)

/-- The private variables of `j`: the variables of its scope that lie in no other constraint. -/
def privateVars (W : Fin m → Fin 3 → Fin n) (j : Fin m) : Finset (Fin n) :=
  univ.filter fun v => (∃ r, W j r = v) ∧ ∀ j' r, W j' r = v → j' = j

/-- The variables fused by gluing `J₁` and `J₂`: `(∂J₁ ∪ ∂J₂) \ ∂(J₁ ∪ J₂)`. -/
def fusedVars (W : Fin m → Fin 3 → Fin n) (J₁ J₂ : Finset (Fin m)) : Finset (Fin n) :=
  (boundary W J₁ ∪ boundary W J₂) \ boundary W (J₁ ∪ J₂)

/-- `vars` is monotone. -/
theorem vars_mono {T T' : Finset (Fin m)} (h : T ⊆ T') : vars W T ⊆ vars W T' := fun _ hv =>
  let ⟨j, hj, r, hr⟩ := mem_vars.1 hv
  mem_vars.2 ⟨j, h hj, r, hr⟩

/-- `vars(J ∪ {j}) = scope(j) ∪ vars(J)`. -/
theorem mem_vars_insert {J : Finset (Fin m)} {j : Fin m} {v : Fin n} :
    v ∈ vars W (insert j J) ↔ (∃ r, W j r = v) ∨ v ∈ vars W J := by
  simp only [mem_vars, Finset.exists_mem_insert]

/-- `vars(J₁ ∪ J₂) = vars(J₁) ∪ vars(J₂)`. -/
theorem mem_vars_union {J₁ J₂ : Finset (Fin m)} {v : Fin n} :
    v ∈ vars W (J₁ ∪ J₂) ↔ v ∈ vars W J₁ ∨ v ∈ vars W J₂ := by
  simp only [mem_vars, Finset.mem_union, or_and_right, exists_or]

/-- For `j ∉ J`: `vars(Jᶜ) = scope(j) ∪ vars((J ∪ {j})ᶜ)`. -/
theorem mem_vars_compl_of_notMem {J : Finset (Fin m)} {j : Fin m} (hj : j ∉ J) {v : Fin n} :
    v ∈ vars W Jᶜ ↔ (∃ r, W j r = v) ∨ v ∈ vars W (insert j J)ᶜ := by
  have he : Jᶜ = insert j (insert j J)ᶜ := by
    ext i
    by_cases hi : i = j
    · subst hi
      simp [hj]
    · simp [hi]
  rw [he, mem_vars_insert]

/-- Membership in `int(J)`. -/
theorem mem_interiorVars {J : Finset (Fin m)} {v : Fin n} :
    v ∈ interiorVars W J ↔ v ∈ vars W J ∧ v ∉ vars W Jᶜ := by
  simp only [interiorVars, boundary, Finset.mem_sdiff, Finset.mem_inter]
  tauto

/-- **Bookkeeping of `T2`.** For `j ∉ J`, `int(J ∪ {j}) = int(J) ∪ A`, with `A` the variables
closed by `j`. -/
theorem interiorVars_insert {J : Finset (Fin m)} {j : Fin m} (hj : j ∉ J) :
    interiorVars W (insert j J) = interiorVars W J ∪ closedBy W J j := by
  ext v
  simp only [interiorVars, closedBy, boundary, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter,
    Finset.mem_image, Finset.mem_univ, true_and, mem_vars_insert, mem_vars_compl_of_notMem hj]
  tauto

/-- For `j ∉ J`, `int(J)` and the variables closed by `j` are disjoint. -/
theorem disjoint_interiorVars_closedBy {J : Finset (Fin m)} {j : Fin m} (hj : j ∉ J) :
    Disjoint (interiorVars W J) (closedBy W J j) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  simp only [interiorVars, closedBy, boundary, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_image,
    Finset.mem_univ, true_and, mem_vars_compl_of_notMem hj] at h1 h2
  tauto

/-- **Bookkeeping of `T2`.** For `j ∉ J`, the variables that leave the boundary,
`A_∂ = ∂J \ ∂(J ∪ {j})`, are closed by `j`. -/
theorem boundary_sdiff_subset_closedBy {J : Finset (Fin m)} {j : Fin m} (hj : j ∉ J) :
    boundary W J \ boundary W (insert j J) ⊆ closedBy W J j := by
  intro v hv
  simp only [closedBy, boundary, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_image,
    Finset.mem_univ, true_and, mem_vars_insert, mem_vars_compl_of_notMem hj] at hv ⊢
  tauto

/-- **Bookkeeping of `T2`.** For `j ∉ J`, `∂(J ∪ {j}) = (∂J \ A) ∪ N`, with `A` the variables
closed by `j` and `N` the new boundary variables: those of the scope of `j` outside `vars(J)`
and outside `A`. The two parts are disjoint (`N` avoids `vars(J) ⊇ ∂J`). -/
theorem boundary_insert {J : Finset (Fin m)} {j : Fin m} (hj : j ∉ J) :
    boundary W (insert j J) =
      (boundary W J \ closedBy W J j) ∪ ((univ.image (W j) \ vars W J) \ closedBy W J j) := by
  ext v
  simp only [closedBy, boundary, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter,
    Finset.mem_image, Finset.mem_univ, true_and, mem_vars_insert, mem_vars_compl_of_notMem hj]
  tauto

/-- The private variables of `j` are closed by `j`, for every `J`. -/
theorem privateVars_subset_closedBy (J : Finset (Fin m)) (j : Fin m) :
    privateVars W j ⊆ closedBy W J j := by
  intro v hv
  simp only [privateVars, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  obtain ⟨⟨r, hr⟩, hp⟩ := hv
  refine Finset.mem_sdiff.2 ⟨Finset.mem_image.2 ⟨r, Finset.mem_univ r, hr⟩, fun hb => ?_⟩
  obtain ⟨j', hj', r', hr'⟩ := mem_vars.1 (Finset.mem_inter.1 hb).2
  exact (Finset.mem_compl.1 hj') (hp j' r' hr' ▸ Finset.mem_insert_self j J)

/-- **Bookkeeping of `T5`.** `int(J₁ ∪ J₂) = int(J₁) ∪ int(J₂) ∪ (∂J₁ ∪ ∂J₂) \ ∂(J₁ ∪ J₂)`, for
every `J₁`, `J₂`. -/
theorem interiorVars_union (J₁ J₂ : Finset (Fin m)) :
    interiorVars W (J₁ ∪ J₂) = interiorVars W J₁ ∪ interiorVars W J₂ ∪ fusedVars W J₁ J₂ := by
  ext v
  have h1 : v ∈ vars W (J₁ ∪ J₂)ᶜ → v ∈ vars W J₁ᶜ :=
    fun h => vars_mono (Finset.compl_subset_compl.2 Finset.subset_union_left) h
  have h2 : v ∈ vars W (J₁ ∪ J₂)ᶜ → v ∈ vars W J₂ᶜ :=
    fun h => vars_mono (Finset.compl_subset_compl.2 Finset.subset_union_right) h
  simp only [interiorVars, fusedVars, boundary, Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_inter, mem_vars_union]
  tauto

/-- If `J₁`, `J₂` are disjoint, `vars(J₂) ⊆ vars(J₁ᶜ)`. -/
theorem vars_subset_vars_compl {J₁ J₂ : Finset (Fin m)} (h : Disjoint J₁ J₂) :
    vars W J₂ ⊆ vars W J₁ᶜ :=
  vars_mono fun _ hi => Finset.mem_compl.2 fun hi' => Finset.disjoint_left.1 h hi' hi

/-- If `J₁`, `J₂` are disjoint, a variable of `int(J₁)` is not a variable of `J₂`. -/
theorem notMem_vars_of_mem_interiorVars {J₁ J₂ : Finset (Fin m)} (h : Disjoint J₁ J₂) {v : Fin n}
    (hv : v ∈ interiorVars W J₁) : v ∉ vars W J₂ := fun h2 =>
  (mem_interiorVars.1 hv).2 (vars_subset_vars_compl h h2)

/-- If `J₁`, `J₂` are disjoint, so are `int(J₁)` and `int(J₂)`. -/
theorem disjoint_interiorVars {J₁ J₂ : Finset (Fin m)} (h : Disjoint J₁ J₂) :
    Disjoint (interiorVars W J₁) (interiorVars W J₂) :=
  Finset.disjoint_left.2 fun _ h1 h2 =>
    notMem_vars_of_mem_interiorVars h h1 (mem_interiorVars.1 h2).1

/-- If `J₁`, `J₂` are disjoint, `int(J₁)` and the fused variables are disjoint. -/
theorem disjoint_interiorVars_fusedVars_left {J₁ J₂ : Finset (Fin m)} (h : Disjoint J₁ J₂) :
    Disjoint (interiorVars W J₁) (fusedVars W J₁ J₂) := by
  refine Finset.disjoint_left.2 fun v h1 h2 => ?_
  rcases Finset.mem_union.1 (Finset.mem_sdiff.1 h2).1 with hb | hb
  · exact (Finset.mem_sdiff.1 h1).2 hb
  · exact notMem_vars_of_mem_interiorVars h h1 (Finset.mem_inter.1 hb).1

/-- If `J₁`, `J₂` are disjoint, `int(J₂)` and the fused variables are disjoint. -/
theorem disjoint_interiorVars_fusedVars_right {J₁ J₂ : Finset (Fin m)} (h : Disjoint J₁ J₂) :
    Disjoint (interiorVars W J₂) (fusedVars W J₁ J₂) := by
  refine Finset.disjoint_left.2 fun v h1 h2 => ?_
  rcases Finset.mem_union.1 (Finset.mem_sdiff.1 h2).1 with hb | hb
  · exact notMem_vars_of_mem_interiorVars h.symm h1 (Finset.mem_inter.1 hb).1
  · exact (Finset.mem_sdiff.1 h1).2 hb

end Vars

/-! ## The lessons `K(j, z)` and `Var(v, z_v)` -/

section Lessons

variable {n m : ℕ} {G : Type*} [Fintype G] [DecidableEq G] {W : Fin m → Fin 3 → Fin n}

/-- `K(j, z)`: the lesson `Con(j, z ∘ W j)` of the assignment `z` at constraint `j`. -/
def conLesson (W : Fin m → Fin 3 → Fin n) (z : Fin n → G) (j : Fin m) : Finset (Port m G) :=
  ports W (.con j fun r => z (W j r))

/-- The lesson `Var(v, z_v)` of the assignment `z` at variable `v`. -/
def varLesson (W : Fin m → Fin 3 → Fin n) (z : Fin n → G) (v : Fin n) : Finset (Port m G) :=
  ports W (.var v (z v))

/-- The lessons `K(j, z)` of distinct constraints are disjoint. -/
theorem disjoint_conLesson (z : Fin n → G) {j j' : Fin m} (h : j ≠ j') :
    Disjoint (conLesson W z j) (conLesson W z j') :=
  disjoint_ports_of_agrees (x := z) (ℓ := .con j fun r => z (W j r))
    (ℓ' := .con j' fun r => z (W j' r)) rfl rfl fun he => h (Label.con.inj he).1

/-- The lessons `Var(v, z_v)` of distinct variables are disjoint. -/
theorem disjoint_varLesson (z : Fin n → G) {v v' : Fin n} (h : v ≠ v') :
    Disjoint (varLesson W z v) (varLesson W z v') :=
  disjoint_ports_of_agrees (x := z) (ℓ := .var v (z v)) (ℓ' := .var v' (z v')) rfl rfl
    fun he => h (Label.var.inj he).1

/-- `K(j, z)` and `Var(v, z_v)` are disjoint. -/
theorem disjoint_conLesson_varLesson (z : Fin n → G) (j : Fin m) (v : Fin n) :
    Disjoint (conLesson W z j) (varLesson W z v) :=
  disjoint_ports_of_agrees (x := z) (ℓ := .con j fun r => z (W j r)) (ℓ' := .var v (z v)) rfl rfl
    fun he => by cases he

/-- The lessons `K(j, z)`, `j ∈ J`, are pairwise disjoint. -/
theorem pairwiseDisjoint_conLesson (z : Fin n → G) (J : Finset (Fin m)) :
    (J : Set (Fin m)).PairwiseDisjoint (conLesson W z) :=
  fun _ _ _ _ h => disjoint_conLesson z h

/-- The lessons `Var(v, z_v)`, `v ∈ S`, are pairwise disjoint. -/
theorem pairwiseDisjoint_varLesson (z : Fin n → G) (S : Finset (Fin n)) :
    (S : Set (Fin n)).PairwiseDisjoint (varLesson W z) :=
  fun _ _ _ _ h => disjoint_varLesson z h

/-- The `Con` part and the `Var` part of a packing of `z` are disjoint. -/
theorem disjoint_biUnion_con_var (z : Fin n → G) (J : Finset (Fin m)) (S : Finset (Fin n)) :
    Disjoint (J.biUnion (conLesson W z)) (S.biUnion (varLesson W z)) := by
  rw [Finset.disjoint_biUnion_left]
  intro j _
  rw [Finset.disjoint_biUnion_right]
  exact fun v _ => disjoint_conLesson_varLesson z j v

/-- `Con` parts over disjoint sets of constraints are disjoint. -/
theorem disjoint_biUnion_con (z : Fin n → G) {J J' : Finset (Fin m)} (h : Disjoint J J') :
    Disjoint (J.biUnion (conLesson W z)) (J'.biUnion (conLesson W z)) := by
  rw [Finset.disjoint_biUnion_left]
  intro j hj
  rw [Finset.disjoint_biUnion_right]
  exact fun j' hj' => disjoint_conLesson z fun e => Finset.disjoint_left.1 h hj (e ▸ hj')

/-- `Var` parts over disjoint sets of variables are disjoint. -/
theorem disjoint_biUnion_var (z : Fin n → G) {S S' : Finset (Fin n)} (h : Disjoint S S') :
    Disjoint (S.biUnion (varLesson W z)) (S'.biUnion (varLesson W z)) := by
  rw [Finset.disjoint_biUnion_left]
  intro v hv
  rw [Finset.disjoint_biUnion_right]
  exact fun v' hv' => disjoint_varLesson z fun e => Finset.disjoint_left.1 h hv (e ▸ hv')

/-- **The block of `j`** (`T3`): the family made of `K(j, z)` and of the `Var(v, z_v)` for the
variables `v` closed by `j`. -/
def block (W : Fin m → Fin 3 → Fin n) (J : Finset (Fin m)) (j : Fin m) (z : Fin n → G) :
    Finset (Finset (Port m G)) :=
  insert (conLesson W z j) ((closedBy W J j).image (varLesson W z))

/-- The union of the block of `j`. -/
theorem biUnion_block (J : Finset (Fin m)) (j : Fin m) (z : Fin n → G) :
    (block W J j z).biUnion id = conLesson W z j ∪ (closedBy W J j).biUnion (varLesson W z) := by
  rw [block, Finset.biUnion_insert, Finset.image_biUnion]
  rfl

/-- Every lesson of the block is the lesson of a label that agrees with `z`. -/
theorem exists_label_of_mem_block {J : Finset (Fin m)} {j : Fin m} {z : Fin n → G}
    {L : Finset (Port m G)} (hL : L ∈ block W J j z) :
    ∃ ℓ : Label n m G, Label.Agrees W z ℓ ∧ ports W ℓ = L := by
  rcases Finset.mem_insert.1 hL with rfl | hL
  · exact ⟨.con j fun r => z (W j r), rfl, rfl⟩
  · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hL
    exact ⟨.var v (z v), rfl, rfl⟩

/-- The lessons of the block are pairwise disjoint (for every `z`). -/
theorem pairwiseDisjoint_block (J : Finset (Fin m)) (j : Fin m) (z : Fin n → G) :
    (block W J j z : Set (Finset (Port m G))).PairwiseDisjoint id := by
  intro L hL L' hL' hne
  obtain ⟨ℓ, hℓ, rfl⟩ := exists_label_of_mem_block (Finset.mem_coe.1 hL)
  obtain ⟨ℓ', hℓ', rfl⟩ := exists_label_of_mem_block (Finset.mem_coe.1 hL')
  exact disjoint_ports_of_agrees hℓ hℓ' fun h => hne (by rw [h])

end Lessons

/-! ## `T1`: the normal form of the cut map -/

section NormalForm

variable {n m : ℕ} {G : Type*} [Fintype G] [DecidableEq G] [Group G]
variable {W : Fin m → Fin 3 → Fin n}

/-- The restriction `z|_{∂J}` of a full assignment to the boundary of `J`. -/
def res (W : Fin m → Fin 3 → Fin n) (J : Finset (Fin m)) (z : Fin n → G) : boundary W J → G :=
  fun v => z v

omit [Fintype G] [DecidableEq G] in
/-- Every boundary value is a restriction: `y = (extendPins y)|_{∂J}`. -/
theorem res_extendPins (J : Finset (Fin m)) (y : boundary W J → G) :
    res W J (extendPins W J y) = y := by
  funext v
  exact extendPins_apply v

/-- **`T1`, normal form of the cut map.** `Φ_J(z|_{∂J})` is the union of the lessons `K(j, z)`,
`j ∈ J`, and `Var(v, z_v)`, `v ∈ int(J)`. These lessons are pairwise disjoint
(`pairwiseDisjoint_conLesson`, `pairwiseDisjoint_varLesson`, `disjoint_cutMap_parts`), whether
or not they are lessons of `C_b`: no satisfiability is used. -/
theorem cutMap_eq_biUnion (J : Finset (Fin m)) (z : Fin n → G) :
    cutMap W J (res W J z) =
      J.biUnion (conLesson W z) ∪ (interiorVars W J).biUnion (varLesson W z) := by
  ext q
  simp only [cutMap, mem_state, Finset.mem_union, Finset.mem_biUnion, conLesson, varLesson,
    mem_ports, interiorVars, Finset.mem_sdiff]
  cases q with
  | con j => simp [StateMem, Label.Mem]
  | sel j => simp [StateMem, Label.Mem]
  | cell j r h =>
    simp only [StateMem, CellIn, Label.Mem, ite_true]
    have e1 : (∃ a ∈ J, j = a ∧ h = z (W a r)) ↔ (j ∈ J ∧ h = z (W j r)) :=
      ⟨fun ⟨_, ha, he, hh⟩ => he ▸ ⟨ha, hh⟩, fun ⟨ha, hh⟩ => ⟨j, ha, rfl, hh⟩⟩
    have e2 : (∃ a, (a ∈ vars W J ∧ a ∉ boundary W J) ∧ W j r = a ∧ h ≠ z a) ↔
        ((W j r ∈ vars W J ∧ W j r ∉ boundary W J) ∧ h ≠ z (W j r)) :=
      ⟨fun ⟨_, ha, he, hh⟩ => he ▸ ⟨ha, hh⟩, fun ⟨ha, hh⟩ => ⟨_, ha, rfl, hh⟩⟩
    rw [e1, e2]
    by_cases hv : W j r ∈ boundary W J
    · have hx : extendPins W J (res W J z) (W j r) = z (W j r) := by simp [extendPins, hv, res]
      simp only [hv, ite_true, hx, not_true_eq_false, and_false, false_and, or_false]
    · simp only [hv, ite_false, not_false_eq_true, and_true]
      constructor
      · intro hj
        by_cases hh : h = z (W j r)
        · exact Or.inl ⟨hj, hh⟩
        · exact Or.inr ⟨mem_vars.2 ⟨j, hj, r, rfl⟩, hh⟩
      · rintro (⟨hj, -⟩ | ⟨hvJ, -⟩)
        · exact hj
        · by_contra hj
          exact hv (Finset.mem_inter.2 ⟨hvJ, mem_vars.2 ⟨j, mem_compl.2 hj, r, rfl⟩⟩)

omit [Group G] in
/-- **`T1`, disjointness.** The `Con` part and the `Var` part of the normal form are disjoint. -/
theorem disjoint_cutMap_parts (J : Finset (Fin m)) (z : Fin n → G) :
    Disjoint (J.biUnion (conLesson W z)) ((interiorVars W J).biUnion (varLesson W z)) :=
  disjoint_biUnion_con_var z J _

/-! ## `T2`: one constraint crosses the cut -/

/-- **`T2`, transition.** For `j ∉ J` and every assignment `z`,
`Φ_{J ∪ {j}}(z|_{∂(J ∪ {j})}) = Φ_J(z|_{∂J}) ∪ K(j, z) ∪ ⋃_{v ∈ A} Var(v, z_v)`, with `A` the
variables closed by `j`. The three pieces are pairwise disjoint (`disjoint_cutMap_conLesson`,
`disjoint_cutMap_closedBy`, `disjoint_conLesson_closedBy`). -/
theorem cutMap_insert {J : Finset (Fin m)} {j : Fin m} (hj : j ∉ J) (z : Fin n → G) :
    cutMap W (insert j J) (res W (insert j J) z) =
      cutMap W J (res W J z) ∪ conLesson W z j ∪ (closedBy W J j).biUnion (varLesson W z) := by
  rw [cutMap_eq_biUnion, cutMap_eq_biUnion, Finset.biUnion_insert, interiorVars_insert hj,
    Finset.union_biUnion]
  ext q
  simp only [Finset.mem_union]
  tauto

/-- **`T2`, disjointness (1).** For `j ∉ J`, `Φ_J(z|_{∂J})` and `K(j, z)` are disjoint. -/
theorem disjoint_cutMap_conLesson {J : Finset (Fin m)} {j : Fin m} (hj : j ∉ J) (z : Fin n → G) :
    Disjoint (cutMap W J (res W J z)) (conLesson W z j) := by
  rw [cutMap_eq_biUnion, Finset.disjoint_union_left, Finset.disjoint_biUnion_left,
    Finset.disjoint_biUnion_left]
  exact ⟨fun j' hj' => disjoint_conLesson z fun h => hj (h ▸ hj'),
    fun v _ => (disjoint_conLesson_varLesson z j v).symm⟩

/-- **`T2`, disjointness (2).** For `j ∉ J`, `Φ_J(z|_{∂J})` and the lessons `Var(v, z_v)` of the
variables closed by `j` are disjoint. -/
theorem disjoint_cutMap_closedBy {J : Finset (Fin m)} {j : Fin m} (hj : j ∉ J) (z : Fin n → G) :
    Disjoint (cutMap W J (res W J z)) ((closedBy W J j).biUnion (varLesson W z)) := by
  rw [cutMap_eq_biUnion, Finset.disjoint_union_left]
  exact ⟨disjoint_biUnion_con_var z J _, disjoint_biUnion_var z (disjoint_interiorVars_closedBy hj)⟩

omit [Group G] in
/-- **`T2`, disjointness (3).** `K(j, z)` and the lessons `Var(v, z_v)` of the variables closed
by `j` are disjoint. -/
theorem disjoint_conLesson_closedBy (J : Finset (Fin m)) (j : Fin m) (z : Fin n → G) :
    Disjoint (conLesson W z j) ((closedBy W J j).biUnion (varLesson W z)) := by
  rw [Finset.disjoint_biUnion_right]
  exact fun v _ => disjoint_conLesson_varLesson z j v

/-- **`T2`, block form.** For `j ∉ J`, `Φ_{J ∪ {j}}(z|_{∂(J ∪ {j})})` is `Φ_J(z|_{∂J})` together
with the union of the block of `j`. -/
theorem cutMap_insert_block {J : Finset (Fin m)} {j : Fin m} (hj : j ∉ J) (z : Fin n → G) :
    cutMap W (insert j J) (res W (insert j J) z) =
      cutMap W J (res W J z) ∪ (block W J j z).biUnion id := by
  rw [cutMap_insert hj, biUnion_block, Finset.union_assoc]

/-- **`T2`, block form, disjointness.** For `j ∉ J`, `Φ_J(z|_{∂J})` is disjoint from the union of
the block of `j`. -/
theorem disjoint_cutMap_block {J : Finset (Fin m)} {j : Fin m} (hj : j ∉ J) (z : Fin n → G) :
    Disjoint (cutMap W J (res W J z)) ((block W J j z).biUnion id) := by
  rw [biUnion_block, Finset.disjoint_union_right]
  exact ⟨disjoint_cutMap_conLesson hj z, disjoint_cutMap_closedBy hj z⟩

/-- **`T2`, the difference.** For `j ∉ J`, `Φ_{J ∪ {j}}(z|_{∂(J ∪ {j})}) \ Φ_J(z|_{∂J})` is the
union of the block of `j`, `K(j, z) ∪ ⋃_{v ∈ A} Var(v, z_v)`. -/
theorem cutMap_insert_sdiff {J : Finset (Fin m)} {j : Fin m} (hj : j ∉ J) (z : Fin n → G) :
    cutMap W (insert j J) (res W (insert j J) z) \ cutMap W J (res W J z) =
      conLesson W z j ∪ (closedBy W J j).biUnion (varLesson W z) := by
  rw [cutMap_insert_block hj, Finset.union_sdiff_cancel_left (disjoint_cutMap_block hj z),
    biUnion_block]

/-- **`T2`, compatibility.** `Φ_J(y) ⊆ Φ_{J'}(y')` iff `J ⊆ J'` and `y`, `y'` agree on
`∂J ∩ ∂J'`. No hypothesis on `G`; every `y` is a restriction (`res_extendPins`). -/
theorem cutMap_subset_cutMap_iff {J J' : Finset (Fin m)} {y : boundary W J → G}
    {y' : boundary W J' → G} :
    cutMap W J y ⊆ cutMap W J' y' ↔
      J ⊆ J' ∧ ∀ v (hv : v ∈ boundary W J) (hv' : v ∈ boundary W J'), y ⟨v, hv⟩ = y' ⟨v, hv'⟩ := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun v hv hv' => ?_⟩
    · have hq : Port.con j ∈ cutMap W J y := mem_state.2 hj
      exact mem_state.1 (h hq)
    · obtain ⟨j, hj, r, rfl⟩ := mem_vars.1 (Finset.mem_inter.1 hv).1
      have hq : Port.cell j r (y ⟨W j r, hv⟩) ∈ cutMap W J y := by
        refine mem_state.2 ?_
        simp only [StateMem, CellIn, hv, ite_true]
        exact ⟨hj, by simp [extendPins, hv]⟩
      have hq' := mem_state.1 (h hq)
      simp only [StateMem, CellIn, hv', ite_true] at hq'
      rw [hq'.2]
      simp [extendPins, hv']
  · rintro ⟨hJ, hy⟩ q hq
    refine mem_state.2 ?_
    have hq := mem_state.1 hq
    cases q with
    | con j => exact hJ hq
    | sel j => exact hJ hq
    | cell j r h =>
      simp only [StateMem, CellIn, ite_true] at hq ⊢
      by_cases hv : W j r ∈ boundary W J
      · simp only [hv, ite_true] at hq
        obtain ⟨hj, hh⟩ := hq
        by_cases hv' : W j r ∈ boundary W J'
        · simp only [hv', ite_true]
          refine ⟨hJ hj, ?_⟩
          rw [hh]
          simp only [extendPins, hv, hv', dite_true]
          exact hy _ hv hv'
        · simp only [hv', ite_false]
          exact hJ hj
      · simp only [hv, ite_false] at hq
        have hv' : W j r ∉ boundary W J' := by
          intro hb
          have hin : W j r ∈ vars W J := mem_vars.2 ⟨j, hq, r, rfl⟩
          have hout : W j r ∈ vars W Jᶜ :=
            vars_mono (Finset.compl_subset_compl.2 hJ) (Finset.mem_inter.1 hb).2
          exact hv (Finset.mem_inter.2 ⟨hin, hout⟩)
        simp only [hv', ite_false]
        exact hJ hq

/-- **`T2`, compatibility, one step.** `Φ_J(y) ⊆ Φ_{J ∪ {j}}(y')` iff `y`, `y'` agree on
`∂J ∩ ∂(J ∪ {j})`. -/
theorem cutMap_subset_cutMap_insert_iff {J : Finset (Fin m)} {j : Fin m} {y : boundary W J → G}
    {y' : boundary W (insert j J) → G} :
    cutMap W J y ⊆ cutMap W (insert j J) y' ↔
      ∀ v (hv : v ∈ boundary W J) (hv' : v ∈ boundary W (insert j J)),
        y ⟨v, hv⟩ = y' ⟨v, hv'⟩ := by
  rw [cutMap_subset_cutMap_iff]
  exact and_iff_right (Finset.subset_insert j J)

/-! ## `T3`: the lived block -/

variable {b : Fin m → G}

/-- **`T3(a)`, the block is valid.** If `z` satisfies constraint `j`, the lessons of the block of
`j` (`K(j, z)` and the `Var(v, z_v)`, `v` closed by `j`) are lessons of `C_b`, pairwise disjoint:
the hypotheses of `LessonSwitch.separator_family`. -/
theorem block_valid {J : Finset (Fin m)} {j : Fin m} {z : Fin n → G} (hz : Sat W b z j) :
    (∀ L ∈ block W J j z, L ∈ curriculum W b) ∧
      (block W J j z : Set (Finset (Port m G))).PairwiseDisjoint id := by
  refine ⟨fun L hL => ?_, pairwiseDisjoint_block J j z⟩
  rcases Finset.mem_insert.1 hL with rfl | hL
  · exact mem_curriculum.2 ⟨.con j fun r => z (W j r), hz, rfl⟩
  · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hL
    exact mem_curriculum.2 ⟨.var v (z v), trivial, rfl⟩

omit [Group G] in
/-- If `z` and `z'` agree off the private variables of `j`, they have the same block union. -/
theorem blockUnion_eq_of_eqOn {J : Finset (Fin m)} {j : Fin m} {z z' : Fin n → G}
    (hzz : ∀ v ∉ privateVars W j, z' v = z v) :
    conLesson W z j ∪ (closedBy W J j).biUnion (varLesson W z) =
      conLesson W z' j ∪ (closedBy W J j).biUnion (varLesson W z') := by
  ext q
  simp only [Finset.mem_union, Finset.mem_biUnion, conLesson, varLesson, mem_ports]
  cases q with
  | con j' => simp [Label.Mem]
  | sel j' => simp [Label.Mem]
  | cell j' r h =>
    simp only [Label.Mem]
    by_cases hp : W j' r ∈ privateVars W j
    · have hj' : j' = j := by
        simp only [privateVars, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact hp.2 j' r rfl
      subst hj'
      have hc : W j' r ∈ closedBy W J j' := privateVars_subset_closedBy J j' hp
      constructor <;> intro _
      · by_cases hh : h = z' (W j' r)
        · exact Or.inl ⟨rfl, hh⟩
        · exact Or.inr ⟨_, hc, rfl, hh⟩
      · by_cases hh : h = z (W j' r)
        · exact Or.inl ⟨rfl, hh⟩
        · exact Or.inr ⟨_, hc, rfl, hh⟩
    · have hz : z' (W j' r) = z (W j' r) := hzz _ hp
      constructor
      · rintro (⟨rfl, hh⟩ | ⟨v, hv, hvr, hh⟩)
        · exact Or.inl ⟨rfl, hh.trans hz.symm⟩
        · subst hvr
          exact Or.inr ⟨_, hv, rfl, hz ▸ hh⟩
      · rintro (⟨rfl, hh⟩ | ⟨v, hv, hvr, hh⟩)
        · exact Or.inl ⟨rfl, hh.trans hz⟩
        · subst hvr
          exact Or.inr ⟨_, hv, rfl, fun e => hh (e.trans hz.symm)⟩

/-- **`T3(b)`, the lived block.** For `j ∉ J`, the difference
`Φ_{J ∪ {j}}(z|_{∂(J ∪ {j})}) \ Φ_J(z|_{∂J})` is a packing union iff `z` can be changed on the
private variables of `j` (those in no other constraint) so as to satisfy `j`. No hypothesis on
`G`. -/
theorem cutMap_insert_sdiff_mem_arrowA_iff {J : Finset (Fin m)} {j : Fin m} (hj : j ∉ J)
    (z : Fin n → G) :
    cutMap W (insert j J) (res W (insert j J) z) \ cutMap W J (res W J z) ∈
        arrowA (curriculum W b) ↔
      ∃ z' : Fin n → G, (∀ v ∉ privateVars W j, z' v = z v) ∧ Sat W b z' j := by
  rw [cutMap_insert_sdiff hj]
  constructor
  · intro hU
    set U := conLesson W z j ∪ (closedBy W J j).biUnion (varLesson W z) with hUdef
    obtain ⟨Q, hsub, hd, hQU⟩ := mem_arrowA_iff.1 hU
    have huniq : ∀ L ∈ Q, ∀ L' ∈ Q, ∀ q, q ∈ L → q ∈ L' → L = L' := by
      intro L hL L' hL' q hqL hqL'
      by_contra hne
      exact Finset.disjoint_left.1 (hd.forall hL hL' hne) hqL hqL'
    have hcov : ∀ q ∈ U, ∃ ℓ, Label.Valid b ℓ ∧ ports W ℓ ∈ Q ∧ q ∈ ports W ℓ := by
      intro q hq
      rw [← hQU] at hq
      obtain ⟨L, hL, hqL⟩ := mem_bigU.1 hq
      obtain ⟨ℓ, hv, rfl⟩ := mem_curriculum.1 (hsub.subset hL)
      exact ⟨ℓ, hv, hL, hqL⟩
    have hin : ∀ ℓ, ports W ℓ ∈ Q → ∀ q ∈ ports W ℓ, q ∈ U :=
      fun ℓ hℓ q hq => hQU ▸ mem_bigU.2 ⟨_, hℓ, hq⟩
    have memU : ∀ j' r h, Port.cell j' r h ∈ U ↔
        (j' = j ∧ h = z (W j r)) ∨ (W j' r ∈ closedBy W J j ∧ h ≠ z (W j' r)) := by
      intro j' r h
      simp only [hUdef, Finset.mem_union, Finset.mem_biUnion, conLesson, varLesson, mem_ports,
        Label.Mem]
      constructor
      · rintro (⟨rfl, hh⟩ | ⟨v, hv, rfl, hh⟩)
        · exact Or.inl ⟨rfl, hh⟩
        · exact Or.inr ⟨hv, hh⟩
      · rintro (⟨rfl, hh⟩ | ⟨hv, hh⟩)
        · exact Or.inl ⟨rfl, hh⟩
        · exact Or.inr ⟨_, hv, rfl, hh⟩
    -- the `Con` lesson of `j` in the packing
    obtain ⟨a, ha, hLa⟩ : ∃ a : Fin 3 → G, a 0 * a 1 * a 2 = b j ∧ ports W (.con j a) ∈ Q := by
      obtain ⟨ℓ, hv, hℓ, hq⟩ := hcov (.con j) (by simp [hUdef, conLesson, Label.Mem])
      cases ℓ with
      | var v g => simp [Label.Mem] at hq
      | con j' a =>
        simp only [mem_ports, Label.Mem] at hq
        subst hq
        exact ⟨a, hv, hℓ⟩
    have hconj : Port.con j ∈ ports W (.con j a) := by simp [Label.Mem]
    -- off the private variables, `a` agrees with `z`
    have hpub : ∀ r, W j r ∉ privateVars W j → a r = z (W j r) := by
      intro r hp
      have hp' : ¬ ∀ j' r', W j' r' = W j r → j' = j := fun hall =>
        hp (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨r, rfl⟩, hall⟩)
      push Not at hp'
      obtain ⟨j', r', hjr', hj'⟩ := hp'
      obtain ⟨ℓ, -, hℓ, hq⟩ := hcov (.cell j r (z (W j r))) ((memU _ _ _).2 (Or.inl ⟨rfl, rfl⟩))
      cases ℓ with
      | con j'' a'' =>
        simp only [mem_ports, Label.Mem] at hq
        obtain ⟨rfl, hh⟩ := hq
        have he := huniq _ hℓ _ hLa (.con j) (by simp [Label.Mem]) hconj
        have hc : Port.cell j r (z (W j r)) ∈ ports W (.con j a) := by
          rw [← he]
          simp [Label.Mem, hh]
        simp only [mem_ports, Label.Mem] at hc
        exact hc.2.symm
      | var v g =>
        simp only [mem_ports, Label.Mem] at hq
        obtain ⟨hv, hg⟩ := hq
        have hc := hin _ hℓ (.cell j' r' (z (W j r)))
          (by simp only [mem_ports, Label.Mem]; exact ⟨hjr'.trans hv, hg⟩)
        rcases (memU _ _ _).1 hc with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact absurd h1 hj'
        · exact absurd (by rw [hjr']) h2
    -- on the private variables, `a` is consistent
    have hcons : ∀ r r', W j r = W j r' → a r = a r' := by
      intro r r' hrr'
      by_cases hp : W j r ∈ privateVars W j
      · have hc : W j r ∈ closedBy W J j := privateVars_subset_closedBy J j hp
        by_contra hne
        have hq : Port.cell j r (a r') ∈ U := by
          rw [memU]
          by_cases hh : a r' = z (W j r)
          · exact Or.inl ⟨rfl, hh⟩
          · exact Or.inr ⟨hc, hh⟩
        obtain ⟨ℓ, -, hℓ, hqℓ⟩ := hcov _ hq
        cases ℓ with
        | con j'' a'' =>
          simp only [mem_ports, Label.Mem] at hqℓ
          obtain ⟨rfl, hh⟩ := hqℓ
          have he := huniq _ hℓ _ hLa (.con j) (by simp [Label.Mem]) hconj
          have hc' : Port.cell j r (a r') ∈ ports W (.con j a) := by
            rw [← he]
            simp [Label.Mem, hh]
          simp only [mem_ports, Label.Mem] at hc'
          exact hne hc'.2.symm
        | var v g =>
          simp only [mem_ports, Label.Mem] at hqℓ
          obtain ⟨hv, hg⟩ := hqℓ
          have he := huniq _ hℓ _ hLa (.cell j r' (a r'))
            (by simp only [mem_ports, Label.Mem]; exact ⟨hrr'.symm.trans hv, hg⟩)
            (by simp [Label.Mem])
          have hc' : Port.con j ∈ ports W (.var v g) := by
            rw [he]
            exact hconj
          simp [Label.Mem] at hc'
      · rw [hpub r hp, hpub r' (hrr' ▸ hp), hrr']
    classical
    let z'' : Fin n → G := fun v => if h : ∃ r, W j r = v then a h.choose else z v
    have hz'' : ∀ r, z'' (W j r) = a r := by
      intro r
      have h : ∃ r', W j r' = W j r := ⟨r, rfl⟩
      show (if h : ∃ r', W j r' = W j r then a h.choose else z (W j r)) = a r
      rw [dite_eq_left h]
      exact hcons _ _ h.choose_spec
    refine ⟨z'', fun v hv => ?_, ?_⟩
    · show (if h : ∃ r, W j r = v then a h.choose else z v) = z v
      split_ifs with h
      · have hs := h.choose_spec
        rw [hpub _ (by rw [hs]; exact hv), hs]
      · rfl
    · show z'' (W j 0) * z'' (W j 1) * z'' (W j 2) = b j
      rw [hz'' 0, hz'' 1, hz'' 2]
      exact ha
  · rintro ⟨z', hzz, hz'⟩
    rw [blockUnion_eq_of_eqOn hzz, ← biUnion_block]
    obtain ⟨hT, hpd⟩ := block_valid (J := J) hz'
    exact LessonSwitch.biUnion_mem_arrowA hT hpd

/-! ## `T5`: fusion of two cuts -/

/-- **`T5`, fusion.** For every `J₁`, `J₂` and every assignment `z`,
`Φ_{J₁ ∪ J₂}(z|_{∂(J₁ ∪ J₂)}) = Φ_{J₁}(z|_{∂J₁}) ∪ Φ_{J₂}(z|_{∂J₂}) ∪ ⋃_v Var(v, z_v)`, the last
union over the fused variables `(∂J₁ ∪ ∂J₂) \ ∂(J₁ ∪ J₂)`. For disjoint `J₁`, `J₂` the three pieces
are pairwise disjoint (`disjoint_cutMap_cutMap`, `disjoint_cutMap_fusedVars_left`,
`disjoint_cutMap_fusedVars_right`). -/
theorem cutMap_union (J₁ J₂ : Finset (Fin m)) (z : Fin n → G) :
    cutMap W (J₁ ∪ J₂) (res W (J₁ ∪ J₂) z) =
      cutMap W J₁ (res W J₁ z) ∪ cutMap W J₂ (res W J₂ z) ∪
        (fusedVars W J₁ J₂).biUnion (varLesson W z) := by
  rw [cutMap_eq_biUnion, cutMap_eq_biUnion, cutMap_eq_biUnion, Finset.union_biUnion,
    interiorVars_union, Finset.union_biUnion, Finset.union_biUnion]
  ext q
  simp only [Finset.mem_union]
  tauto

/-- **`T5`, disjointness (1).** For disjoint `J₁`, `J₂`, `Φ_{J₁}(z|_{∂J₁})` and
`Φ_{J₂}(z|_{∂J₂})` are disjoint. -/
theorem disjoint_cutMap_cutMap {J₁ J₂ : Finset (Fin m)} (h : Disjoint J₁ J₂) (z : Fin n → G) :
    Disjoint (cutMap W J₁ (res W J₁ z)) (cutMap W J₂ (res W J₂ z)) := by
  rw [cutMap_eq_biUnion, cutMap_eq_biUnion, Finset.disjoint_union_left,
    Finset.disjoint_union_right, Finset.disjoint_union_right]
  exact ⟨⟨disjoint_biUnion_con z h, disjoint_biUnion_con_var z J₁ _⟩,
    ⟨(disjoint_biUnion_con_var z J₂ _).symm, disjoint_biUnion_var z (disjoint_interiorVars h)⟩⟩

/-- **`T5`, disjointness (2).** For disjoint `J₁`, `J₂`, `Φ_{J₁}(z|_{∂J₁})` and the lessons
`Var(v, z_v)` of the fused variables are disjoint. -/
theorem disjoint_cutMap_fusedVars_left {J₁ J₂ : Finset (Fin m)} (h : Disjoint J₁ J₂)
    (z : Fin n → G) :
    Disjoint (cutMap W J₁ (res W J₁ z)) ((fusedVars W J₁ J₂).biUnion (varLesson W z)) := by
  rw [cutMap_eq_biUnion, Finset.disjoint_union_left]
  exact ⟨disjoint_biUnion_con_var z J₁ _,
    disjoint_biUnion_var z (disjoint_interiorVars_fusedVars_left h)⟩

/-- **`T5`, disjointness (3).** For disjoint `J₁`, `J₂`, `Φ_{J₂}(z|_{∂J₂})` and the lessons
`Var(v, z_v)` of the fused variables are disjoint. -/
theorem disjoint_cutMap_fusedVars_right {J₁ J₂ : Finset (Fin m)} (h : Disjoint J₁ J₂)
    (z : Fin n → G) :
    Disjoint (cutMap W J₂ (res W J₂ z)) ((fusedVars W J₁ J₂).biUnion (varLesson W z)) := by
  rw [cutMap_eq_biUnion, Finset.disjoint_union_left]
  exact ⟨disjoint_biUnion_con_var z J₂ _,
    disjoint_biUnion_var z (disjoint_interiorVars_fusedVars_right h)⟩

end NormalForm

/-! ## `C2`: lesson commutation for separators -/

section Commutation

variable {α : Type*} [DecidableEq α]

/-- A packing union `x` is a packing union of every sub-curriculum `c.filter p` that keeps the
lessons inside `x`: the lessons of its packing lie inside it. -/
theorem mem_arrowA_filter {c : List (Finset α)} {x : Finset α} (p : Finset α → Bool)
    (hx : x ∈ arrowA c) (hp : ∀ M, M ⊆ x → p M = true) : x ∈ arrowA (c.filter p) := by
  obtain ⟨P, hP, hd, rfl⟩ := hx
  refine ⟨P, ?_, hd, rfl⟩
  have hPf : P.filter p = P := List.filter_eq_self.2 fun M hM => hp M (subset_bigU hM)
  rw [← hPf]
  exact hP.filter _

/-- A Boolean separator in the orientation of `PinnedSplit.lean` (`false` on `arrowA c`, `true`
on `arrowB c`) gives the separator `{w | D w = false}` of `LessonSwitch.lean`. -/
theorem isSeparator_lessonSwitch [Fintype α] {c : List (Finset α)} {D : Finset α → Bool}
    (hD : IsSeparator D (arrowA c) (arrowB c)) : LessonSwitch.IsSeparator c {w | D w = false} := by
  refine ⟨fun w hw => hD.1 w hw, Set.eq_empty_iff_forall_notMem.2 fun w ⟨h, hw⟩ => ?_⟩
  have h' : D w = false := h
  rw [hD.2 w hw] at h'
  exact Bool.noConfusion h'

/-- **Block switching.** Let `T` be a pairwise disjoint family of lessons of `c` and `x` a state
disjoint from its union `U`. If `x` is a packing union, or `x ∪ U` is the complement of one,
every separator takes the same value on `x` and on `x ∪ U`. This is
`LessonSwitch.separator_family` with the sub-family `T` itself; its residual hypotheses follow from
`mem_arrowA_filter`. -/
theorem separator_block [Fintype α] {c : List (Finset α)} {D : Finset α → Bool}
    {T : Finset (Finset α)} {x : Finset α} (hD : IsSeparator D (arrowA c) (arrowB c))
    (hT : ∀ L ∈ T, L ∈ c) (hpd : (T : Set (Finset α)).PairwiseDisjoint id)
    (hxT : Disjoint x (T.biUnion id)) (hx : x ∈ arrowA c ∨ x ∪ T.biUnion id ∈ arrowB c) :
    D (x ∪ T.biUnion id) = D x := by
  have key := LessonSwitch.separator_family (isSeparator_lessonSwitch hD) hT hpd hxT ?_
    (subset_refl T)
  · have key' : D (x ∪ T.biUnion id) = false ↔ D x = false := key
    revert key'
    cases D (x ∪ T.biUnion id) <;> cases D x <;> simp
  · rcases hx with hx | hx
    · exact Or.inl (mem_arrowA_filter _ hx fun M hM => decide_eq_true fun L hL =>
        (hxT.mono_left hM).mono_right (Finset.subset_biUnion_of_mem id hL))
    · right
      have he : (univ \ T.biUnion id) \ x = univ \ (x ∪ T.biUnion id) := by
        rw [sdiff_sdiff_left, Finset.sup_eq_union, Finset.union_comm]
      rw [he]
      exact mem_arrowA_filter _ hx fun M hM => decide_eq_true fun L hL =>
        ((Finset.sdiff_disjoint : Disjoint (univ \ (x ∪ T.biUnion id)) (x ∪ T.biUnion id)).mono_left
          hM).mono_right
          ((Finset.subset_biUnion_of_mem id hL).trans Finset.subset_union_right)

variable {n m : ℕ} {G : Type*} [Fintype G] [DecidableEq G] [Group G]
variable {W : Fin m → Fin 3 → Fin n} {b : Fin m → G}

/-- **`C2`, lesson commutation.** Let `D` separate `(A_C, B_C)` (`false` on `A_C`, `true` on
`B_C`), `j ∉ J` and `z ⊨ j`. If `Φ_J(z|_{∂J}) ∈ A_C` or `Φ_{J ∪ {j}}(z|_{∂(J ∪ {j})}) ∈ B_C`, then
`f_J(z|_{∂J}) = f_{J ∪ {j}}(z|_{∂(J ∪ {j})})`, with `f_J = D ∘ Φ_J`. -/
theorem sep_cutMap_insert {D : Finset (Port m G) → Bool}
    (hD : IsSeparator D (arrowA (curriculum W b)) (arrowB (curriculum W b)))
    {J : Finset (Fin m)} {j : Fin m} (hj : j ∉ J) {z : Fin n → G} (hz : Sat W b z j)
    (h : cutMap W J (res W J z) ∈ arrowA (curriculum W b) ∨
      cutMap W (insert j J) (res W (insert j J) z) ∈ arrowB (curriculum W b)) :
    D (cutMap W J (res W J z)) = D (cutMap W (insert j J) (res W (insert j J) z)) := by
  obtain ⟨hT, hpd⟩ := block_valid (J := J) hz
  rw [cutMap_insert_block hj] at h ⊢
  exact (separator_block hD hT hpd (disjoint_cutMap_block hj z) h).symm

/-- **`C2`, past case.** If `z ⊨ j`, `j ∉ J` and `z|_{∂J} ∈ U_J`, then
`f_J(z|_{∂J}) = f_{J ∪ {j}}(z|_{∂(J ∪ {j})})`. No hypothesis on `G`. -/
theorem sep_cutMap_insert_of_cutU {D : Finset (Port m G) → Bool}
    (hD : IsSeparator D (arrowA (curriculum W b)) (arrowB (curriculum W b)))
    {J : Finset (Fin m)} {j : Fin m} (hj : j ∉ J) {z : Fin n → G} (hz : Sat W b z j)
    (hy : res W J z ∈ cutU W b J) :
    D (cutMap W J (res W J z)) = D (cutMap W (insert j J) (res W (insert j J) z)) :=
  sep_cutMap_insert hD hj hz (Or.inl (cutMap_mem_arrowA hy))

/-- **`C2`, future case.** If `z ⊨ j`, `j ∉ J` and `z|_{∂(J ∪ {j})} ∈ V_{J ∪ {j}}`, then
`f_J(z|_{∂J}) = f_{J ∪ {j}}(z|_{∂(J ∪ {j})})`. No hypothesis on `G`. -/
theorem sep_cutMap_insert_of_cutV {D : Finset (Port m G) → Bool}
    (hD : IsSeparator D (arrowA (curriculum W b)) (arrowB (curriculum W b)))
    {J : Finset (Fin m)} {j : Fin m} (hj : j ∉ J) {z : Fin n → G} (hz : Sat W b z j)
    (hy : res W (insert j J) z ∈ cutV W b (insert j J)) :
    D (cutMap W J (res W J z)) = D (cutMap W (insert j J) (res W (insert j J) z)) :=
  sep_cutMap_insert hD hj hz (Or.inr (cutMap_mem_arrowB hy))

end Commutation

/-! ## `C3`: freedom on the neutral states -/

section Freedom

variable {n m : ℕ} {G : Type*} [Fintype G] [DecidableEq G] [Group G]
variable {W : Fin m → Fin 3 → Fin n} {b : Fin m → G}

/-- `J` is read off the `c` ports of `Φ_J(y)`. -/
theorem eq_of_cutMap_eq {J J' : Finset (Fin m)} {y : boundary W J → G} {y' : boundary W J' → G}
    (h : cutMap W J y = cutMap W J' y') : J = J' := by
  ext j
  have hj : Port.con j ∈ cutMap W J y ↔ Port.con j ∈ cutMap W J' y' := by rw [h]
  simpa [cutMap, mem_state, StateMem] using hj

/-- `y` is read off the cells of `Φ_J(y)`: `Φ_J` is injective. No hypothesis on `G`. -/
theorem cutMap_injective (J : Finset (Fin m)) :
    Function.Injective (cutMap W J : (boundary W J → G) → Finset (Port m G)) := by
  intro y y' h
  funext ⟨v, hv⟩
  obtain ⟨j, hj, r, rfl⟩ := mem_vars.1 (Finset.mem_inter.1 hv).1
  have hq : Port.cell j r (y ⟨W j r, hv⟩) ∈ cutMap W J y := by
    refine mem_state.2 ?_
    simp only [StateMem, CellIn, hv, ite_true]
    exact ⟨hj, by simp [extendPins, hv]⟩
  rw [h] at hq
  have hq' := mem_state.1 hq
  simp only [StateMem, CellIn, hv, ite_true] at hq'
  rw [hq'.2]
  simp [extendPins, hv]

/-- **`C3`, injectivity.** `(J, y) ↦ Φ_J(y)` is injective. -/
theorem cutMap_sigma_injective :
    Function.Injective fun p : (Σ J : Finset (Fin m), boundary W J → G) => cutMap W p.1 p.2 := by
  rintro ⟨J, y⟩ ⟨J', y'⟩ h
  obtain rfl : J = J' := eq_of_cutMap_eq h
  exact Sigma.ext rfl (heq_of_eq (cutMap_injective J h))

/-- If `b` is unsatisfiable, `A_C` and `B_C` are disjoint (Corollary 1 of
`GadgetCurriculum.lean`). -/
theorem disjoint_arrowA_arrowB (hb : ¬ Satisfiable W b) :
    Disjoint (arrowA (curriculum W b)) (arrowB (curriculum W b)) :=
  (arrow_disjoint_iff _).2 fun h => hb (satisfiable_iff_exists_exactCover.2 h)

/-- **`C3`, freedom.** If `b` is unsatisfiable, every assignment of values to the neutral states
(neither in `A_C` nor in `B_C`) is the restriction of a separator. -/
theorem exists_separator_eqOn_neutral (hb : ¬ Satisfiable W b) (g : Finset (Port m G) → Bool) :
    ∃ D, IsSeparator D (arrowA (curriculum W b)) (arrowB (curriculum W b)) ∧
      ∀ w, w ∉ arrowA (curriculum W b) → w ∉ arrowB (curriculum W b) → D w = g w := by
  classical
  refine ⟨fun w => if w ∈ arrowA (curriculum W b) then false
    else if w ∈ arrowB (curriculum W b) then true else g w,
    ⟨fun w hw => by simp [hw], fun w hw => ?_⟩, fun w hA hB => by simp [hA, hB]⟩
  have hA : w ∉ arrowA (curriculum W b) := fun hA =>
    Set.disjoint_left.1 (disjoint_arrowA_arrowB hb) hA hw
  simp [hA, hw]

/-- **`C3`, freedom on cut states.** If `b` is unsatisfiable, every assignment of values to the
neutral cut states `Φ_J(y)` (one value for each pair `(J, y)`) is realised by a separator. -/
theorem exists_separator_cutMap (hb : ¬ Satisfiable W b)
    (g : (Σ J : Finset (Fin m), boundary W J → G) → Bool) :
    ∃ D, IsSeparator D (arrowA (curriculum W b)) (arrowB (curriculum W b)) ∧
      ∀ (J : Finset (Fin m)) (y : boundary W J → G), cutMap W J y ∉ arrowA (curriculum W b) →
        cutMap W J y ∉ arrowB (curriculum W b) → D (cutMap W J y) = g ⟨J, y⟩ := by
  classical
  obtain ⟨D, hD, hDg⟩ := exists_separator_eqOn_neutral hb fun w =>
    if h : ∃ p : (Σ J : Finset (Fin m), boundary W J → G), cutMap W p.1 p.2 = w then g h.choose
    else false
  refine ⟨D, hD, fun J y hA hB => ?_⟩
  have h : ∃ p : (Σ J : Finset (Fin m), boundary W J → G), cutMap W p.1 p.2 = cutMap W J y :=
    ⟨⟨J, y⟩, rfl⟩
  rw [hDg _ hA hB, dite_eq_left h]
  exact congrArg g (cutMap_sigma_injective h.choose_spec)

/-- **`C3`, no further relation.** If `b` is unsatisfiable, two distinct neutral cut states are
told apart by some separator: beyond the values forced on `A_C` and `B_C`, no relation between
the values `f_J(y)` holds for all separators. -/
theorem exists_separator_ne (hb : ¬ Satisfiable W b) {J J' : Finset (Fin m)}
    {y : boundary W J → G} {y' : boundary W J' → G}
    (hne : (⟨J, y⟩ : Σ J : Finset (Fin m), boundary W J → G) ≠ ⟨J', y'⟩)
    (hA : cutMap W J y ∉ arrowA (curriculum W b)) (hB : cutMap W J y ∉ arrowB (curriculum W b))
    (hA' : cutMap W J' y' ∉ arrowA (curriculum W b))
    (hB' : cutMap W J' y' ∉ arrowB (curriculum W b)) :
    ∃ D, IsSeparator D (arrowA (curriculum W b)) (arrowB (curriculum W b)) ∧
      D (cutMap W J y) ≠ D (cutMap W J' y') := by
  classical
  obtain ⟨D, hD, hDg⟩ := exists_separator_cutMap hb fun p => decide (p = ⟨J, y⟩)
  refine ⟨D, hD, ?_⟩
  rw [hDg J y hA hB, hDg J' y' hA' hB']
  simpa using hne.symm

end Freedom

end CutTransition
