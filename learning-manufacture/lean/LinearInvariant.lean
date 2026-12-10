import ArrowInvariant

/-! # Linear invariants: fibres, subspaces and the cover equations

Model of `ArrowInvariant.lean` (namespace `ArrowInvariant`, on `M2` from `ArrowPair.lean`): ports
form a finite type `α`, a curriculum `c` is a list of lessons, a state is a `Finset α`, and an
invariant (`Invariant c I`) contains the empty state, excludes the full state and is closed under
lived steps `w ↦ w ∪ L` (`L ∈ c` disjoint from `w`).

Here a state is read through a feature map `f : Finset α → β`, and the invariants studied are
pullbacks `f ⁻¹' S`. In the linear case `f w = u (ind K w)`, where `ind K w : α → K` is the
indicator vector of `w` over a semiring `K` and `u : (α → K) →ₗ[K] M` is a linear map. A submodule
`V` of `M` gives the **subspace invariant candidate** `subInv u V = {w | u (ind K w) ∈ V}`; a
weighting `a : α → K` gives the rank-one candidate `linInv a = {w | ∑ p ∈ w, a p = 0}`
(`linInv_eq_subInv`).

Main results
1. Fibres. `image_univ_notMem_of_saturated` : if an invariant is a union of fibres of `f`, then
   `f univ` is not the image of a packing union; `not_invariant_preimage` : so if
   `f univ ∈ f '' arrowA c`, no pullback `f ⁻¹' S` is an invariant;
   `not_invariant_of_mem_image` : the linear form (any rank, any target set `S`).
2. Indicator vectors. `ind_empty`, `ind_univ`, `ind_union_of_disjoint`, `sum_ind_smul`.
3. Subspace invariants. `subInv_eq_preimage` : `subInv u V` is a pullback, so 1 applies;
   `invariant_subInv_iff` : `subInv u V` is an invariant iff `u` sends every lesson into `V` and
   the full state outside `V`; `invariant_linInv_iff` : the rank-one case (`a` sums to zero on
   every lesson and has nonzero total).
4. Cover equations. `ind_eq_sum_of_cover` : a solution `x` of the cover equations of a port set
   `U` writes the indicator of `U` as `∑_{L ∈ c, L ⊆ U} x L • ind K L`;
   `subInv_subset_compl_testOf` : every subspace invariant lies inside the cover-equation
   invariant `(testOf (CoverEq K c))ᶜ` of `ArrowInvariant.lean`;
   `not_invariant_subInv_of_coverEq` : so solvable cover equations of all ports kill every
   subspace invariant, of every rank; `invariant_linInv_of_linear` : a linear certificate gives
   the rank-one invariant, inside the invariant of `invariant_of_linear`.
5. Equivalence. `exists_invariant_linInv_iff` : a rank-one invariant `linInv a` exists iff the
   cover equations of all ports are unsolvable over the field `K`;
   `coverEq_univ_iff_forall_not_invariant_subInv` : the cover equations are solvable iff no
   subspace invariant exists, in modules of every universe containing `K`;
   `exists_invariant_subInv_iff` : the same with `M = K`. Rank one is therefore as strong as every
   rank.

Reading: a linear test of any rank `r` (a map `u` to `K^r` and a subspace `V`) is an invariant
only if the cover equations of all ports are unsolvable over `K`; then a single linear form (rank
one) already gives one, and every such invariant lies inside the cover-equation invariant.
-/

set_option linter.unusedSectionVars false

namespace LinearInvariant

open Finset M2 ArrowInvariant

universe u v

variable {α : Type*} [DecidableEq α] [Fintype α]

/-! ## Fibres -/

/-- **Fibre lemma, saturated form.** If an invariant `I` is a union of fibres of `f` (with `w`, it
contains every `w'` with `f w' = f w`), then the full state has an image under `f` that no packing
union has. -/
theorem image_univ_notMem_of_saturated {β : Type*} {c : List (Finset α)} {I : Set (Finset α)}
    (hI : Invariant c I) (f : Finset α → β) (hsat : ∀ w w', w ∈ I → f w' = f w → w' ∈ I) :
    f univ ∉ f '' arrowA c := by
  rintro ⟨w, hw, hfw⟩
  exact hI.2.1 (hsat w univ (arrowA_subset hI hw) hfw.symm)

/-- **Fibre lemma.** If the full state has the same image under `f` as some packing union, no
pullback `f ⁻¹' S` is an invariant. -/
theorem not_invariant_preimage {β : Type*} {c : List (Finset α)} (f : Finset α → β) (S : Set β)
    (h : f univ ∈ f '' arrowA c) : ¬ Invariant c (f ⁻¹' S) := fun hI =>
  image_univ_notMem_of_saturated hI f (fun w w' hw hf => by
    show f w' ∈ S
    rw [hf]
    exact hw) h

/-! ## Indicator vectors -/

/-- The indicator vector of a state over a semiring `K`. -/
def ind (K : Type*) [Semiring K] (w : Finset α) : α → K := fun p => if p ∈ w then 1 else 0

section Semiring

variable {K : Type*} [Semiring K]

omit [Fintype α] in
/-- Value of an indicator vector. -/
@[simp]
theorem ind_apply (w : Finset α) (p : α) : ind K w p = if p ∈ w then 1 else 0 := rfl

omit [Fintype α] in
/-- The empty state has the zero indicator. -/
@[simp]
theorem ind_empty : ind K (∅ : Finset α) = 0 := by
  funext p
  simp

/-- The full state has the all-ones indicator. -/
@[simp]
theorem ind_univ : ind K (univ : Finset α) = 1 := by
  funext p
  simp

omit [Fintype α] in
/-- **Indicators add over disjoint unions**, in particular over a lived step. -/
theorem ind_union_of_disjoint {w L : Finset α} (h : Disjoint w L) :
    ind K (w ∪ L) = ind K w + ind K L := by
  funext p
  by_cases hw : p ∈ w
  · have hL : p ∉ L := Finset.disjoint_left.1 h hw
    simp [hw, hL]
  · by_cases hL : p ∈ L <;> simp [hw, hL]

/-- Pairing an indicator with a family of vectors sums the family over the state. -/
theorem sum_ind_smul {M : Type*} [AddCommMonoid M] [Module K M] (w : Finset α) (v : α → M) :
    ∑ p, ind K w p • v p = ∑ p ∈ w, v p := by
  simp only [ind_apply, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- The linear form of a weighting `a`, evaluated on an indicator, is the weight of the state. -/
theorem linearCombination_ind (a : α → K) (w : Finset α) :
    Fintype.linearCombination K a (ind K w) = ∑ p ∈ w, a p := by
  rw [Fintype.linearCombination_apply, sum_ind_smul]

/-! ## Subspace invariants -/

variable {M : Type*} [AddCommMonoid M] [Module K M]

/-- The pullback of a submodule `V` along `w ↦ u (ind K w)`: the candidate subspace invariant. -/
def subInv (u : (α → K) →ₗ[K] M) (V : Submodule K M) : Set (Finset α) :=
  {w | u (ind K w) ∈ V}

/-- The candidate of a weighting `a`: the states of weight zero. -/
def linInv (a : α → K) : Set (Finset α) :=
  {w | ∑ p ∈ w, a p = 0}

/-- `subInv u V` is the pullback of `V` along the feature map `w ↦ u (ind K w)`. -/
theorem subInv_eq_preimage (u : (α → K) →ₗ[K] M) (V : Submodule K M) :
    subInv u V = (fun w => u (ind K w)) ⁻¹' (V : Set M) := rfl

/-- The rank-one candidate is the subspace candidate of the linear form of `a` and the zero
subspace. -/
theorem linInv_eq_subInv (a : α → K) :
    linInv a = subInv (Fintype.linearCombination K a) (⊥ : Submodule K K) := by
  ext w
  simp only [linInv, subInv, Set.mem_ofPred_eq, Submodule.mem_bot, linearCombination_ind]

/-- **Subspace invariants.** `subInv u V` is an invariant iff `u` sends the indicator of every
lesson into `V` and the all-ones vector outside `V`. (Forward: one lived step from the empty
state; backward: `u 0 = 0 ∈ V` and indicators add over lived steps.) -/
theorem invariant_subInv_iff {c : List (Finset α)} (u : (α → K) →ₗ[K] M) (V : Submodule K M) :
    Invariant c (subInv u V) ↔ (∀ L ∈ c, u (ind K L) ∈ V) ∧ u (ind K univ) ∉ V := by
  constructor
  · rintro ⟨h0, hu, hcl⟩
    refine ⟨fun L hL => ?_, hu⟩
    have h := hcl ∅ L h0 hL (Finset.disjoint_empty_right L)
    rwa [Finset.empty_union] at h
  · rintro ⟨hL, hu⟩
    refine ⟨?_, hu, fun w L hw hLc hd => ?_⟩
    · show u (ind K ∅) ∈ V
      rw [ind_empty, map_zero]
      exact V.zero_mem
    · show u (ind K (w ∪ L)) ∈ V
      rw [ind_union_of_disjoint hd.symm, map_add]
      exact V.add_mem hw (hL L hLc)

/-- **Rank-one invariants.** `linInv a` is an invariant iff `a` sums to zero on every lesson and
has nonzero total: exactly the linear certificates of `ArrowPair.lean`. -/
theorem invariant_linInv_iff {c : List (Finset α)} (a : α → K) :
    Invariant c (linInv a) ↔ (∀ L ∈ c, ∑ p ∈ L, a p = 0) ∧ ∑ p, a p ≠ 0 := by
  rw [linInv_eq_subInv, invariant_subInv_iff]
  simp only [Submodule.mem_bot, linearCombination_ind]

/-- **Fibre lemma, linear form (any rank).** If `u` takes the same value on the all-ones vector
as on the indicator of some packing union, then no pullback `{w | u (ind K w) ∈ S}` is an
invariant, whatever the set `S` (for instance `M = Fin r → K` and `S` a subspace). -/
theorem not_invariant_of_mem_image {c : List (Finset α)} (u : (α → K) →ₗ[K] M) (S : Set M)
    (h : u (ind K univ) ∈ u '' (ind K '' arrowA c)) : ¬ Invariant c {w | u (ind K w) ∈ S} := by
  rw [Set.image_image] at h
  exact not_invariant_preimage (fun w => u (ind K w)) S h

/-! ## Cover equations kill subspace invariants -/

/-- **Key identity.** If `x` solves the cover equations of the port set `U`
(`∑_{L ∈ c, L ⊆ U, p ∈ L} x L = 1` for `p ∈ U`), the indicator of `U` is the combination
`∑_{L ∈ c, L ⊆ U} x L • ind K L` of lesson indicators. Outside `U` both sides vanish, since no
lesson inside `U` contains the port. -/
theorem ind_eq_sum_of_cover {c : List (Finset α)} {U : Finset α} {x : Finset α → K}
    (hx : ∀ p ∈ U, ∑ L ∈ c.toFinset with (L ⊆ U ∧ p ∈ L), x L = 1) :
    ind K U = ∑ L ∈ c.toFinset with L ⊆ U, x L • ind K L := by
  funext p
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, ind_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, Finset.filter_filter]
  by_cases hp : p ∈ U
  · rw [ite_eq_left hp, hx p hp]
  · rw [ite_eq_right hp]
    refine (Finset.sum_eq_zero fun L hL => ?_).symm
    exact absurd ((Finset.mem_filter.1 hL).2.1 (Finset.mem_filter.1 hL).2.2) hp

end Semiring

section Field

variable {K : Type u} [Field K] {M : Type*} [AddCommMonoid M] [Module K M]

/-- **Every subspace invariant lies in the cover-equation invariant.** If `subInv u V` is an
invariant and `w` is in it, the cover equations of `univ \ w` are unsolvable over `K`: otherwise
the indicator of `univ \ w` is a combination of lesson indicators (`ind_eq_sum_of_cover`), so `u`
sends it into `V`, and adding `w` sends the all-ones vector into `V`. -/
theorem subInv_subset_compl_testOf {c : List (Finset α)} {u : (α → K) →ₗ[K] M}
    {V : Submodule K M} (hI : Invariant c (subInv u V)) :
    subInv u V ⊆ (testOf (CoverEq K c))ᶜ := by
  intro w hw hcov
  obtain ⟨x, hx⟩ := hcov
  obtain ⟨hL, hu⟩ := (invariant_subInv_iff u V).1 hI
  apply hu
  have e : ind K (univ : Finset α) = ind K w + ind K (univ \ w) := by
    rw [← ind_union_of_disjoint Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ w)]
  rw [e, map_add, ind_eq_sum_of_cover hx, map_sum]
  refine V.add_mem hw (V.sum_mem fun L hL' => ?_)
  rw [map_smul]
  exact V.smul_mem _ (hL L (List.mem_toFinset.1 (Finset.mem_filter.1 hL').1))

/-- **Cover equations kill subspace invariants.** If the cover equations of all ports are
solvable over `K`, no subspace candidate `subInv u V` is an invariant, for any module `M`, any
linear map `u` and any submodule `V`. -/
theorem not_invariant_subInv_of_coverEq {c : List (Finset α)} (h : CoverEq K c univ)
    (u : (α → K) →ₗ[K] M) (V : Submodule K M) : ¬ Invariant c (subInv u V) := fun hI =>
  subInv_subset_compl_testOf hI hI.1 (by
    show CoverEq K c (univ \ ∅)
    rwa [Finset.sdiff_empty])

/-- A linear certificate `a` gives the rank-one invariant `linInv a`, which lies inside the
invariant of `invariant_of_linear`. -/
theorem invariant_linInv_of_linear {c : List (Finset α)} {a : α → K}
    (ha : ∀ L ∈ c, ∑ p ∈ L, a p = 0) (htot : ∑ p, a p ≠ 0) :
    Invariant c (linInv a) ∧ linInv a ⊆ (testOf (CoverEq K c))ᶜ := by
  have hI := (invariant_linInv_iff a).2 ⟨ha, htot⟩
  refine ⟨hI, ?_⟩
  rw [linInv_eq_subInv] at hI ⊢
  exact subInv_subset_compl_testOf hI

/-! ## The equivalence -/

/-- **Rank-one equivalence.** Over a field `K`, some weighting `a` makes `linInv a` an invariant
iff the cover equations of all ports have no solution over `K` (Fredholm alternative,
`cover_eq_solvable_iff`). -/
theorem exists_invariant_linInv_iff {c : List (Finset α)} :
    (∃ a : α → K, Invariant c (linInv a)) ↔ ¬ CoverEq K c univ := by
  rw [coverEq_univ_iff, cover_eq_solvable_iff, not_not]
  simp only [invariant_linInv_iff]

/-- **Equivalence, rank one inside `K`.** Some linear form `u : (α → K) →ₗ[K] K` and subspace `V`
of `K` give an invariant `subInv u V` iff the cover equations of all ports are unsolvable. -/
theorem exists_invariant_subInv_iff {c : List (Finset α)} :
    (∃ (u : (α → K) →ₗ[K] K) (V : Submodule K K), Invariant c (subInv u V)) ↔
      ¬ CoverEq K c univ := by
  constructor
  · rintro ⟨u, V, hI⟩ h
    exact not_invariant_subInv_of_coverEq h u V hI
  · intro h
    obtain ⟨a, ha⟩ := exists_invariant_linInv_iff.2 h
    rw [linInv_eq_subInv] at ha
    exact ⟨_, _, ha⟩

/-- **Equivalence, every rank.** Over a field `K`, the cover equations of all ports are solvable
iff no subspace candidate is an invariant: for every `K`-module `M` (in any universe containing
`K`), every linear map `u : (α → K) →ₗ[K] M` and every submodule `V`, `subInv u V` is not an
invariant. For the converse, a rank-one invariant is carried into `ULift K`. -/
theorem coverEq_univ_iff_forall_not_invariant_subInv {c : List (Finset α)} :
    CoverEq K c univ ↔ ∀ (M : Type (max u v)) [AddCommMonoid M] [Module K M]
      (u : (α → K) →ₗ[K] M) (V : Submodule K M), ¬ Invariant c (subInv u V) := by
  refine ⟨fun h M _ _ u V => not_invariant_subInv_of_coverEq h u V, fun h => ?_⟩
  by_contra hc
  obtain ⟨a, ha⟩ := exists_invariant_linInv_iff.2 hc
  let e : K ≃ₗ[K] ULift.{v} K := (ULift.moduleEquiv (R := K)).symm
  refine h (ULift.{v} K) (e.toLinearMap ∘ₗ Fintype.linearCombination K a) ⊥ ?_
  have hs : subInv (e.toLinearMap ∘ₗ Fintype.linearCombination K a) ⊥ = linInv a := by
    ext w
    simp only [subInv, linInv, Set.mem_ofPred_eq, Submodule.mem_bot, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff, linearCombination_ind]
  rw [hs]
  exact ha

end Field

/-! ## Examples -/

/-- The triangle on 3 ports: the all-ones weighting over `ZMod 2` gives the rank-one invariant of
the states of even size. -/
example : Invariant ([{0, 1}, {1, 2}, {0, 2}] : List (Finset (Fin 3)))
    (linInv fun _ => (1 : ZMod 2)) :=
  (invariant_linInv_iff _).2 ⟨by decide, by decide⟩

end LinearInvariant
