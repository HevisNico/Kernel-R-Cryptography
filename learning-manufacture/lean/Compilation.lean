import HostMap
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Solvable

/-! # Compilation over `A₅`: equivariance, symmetrization and the finite facts

Formalises the deterministic core of the compilation of the unique-completion target of the
host map, as refereed. Part A, for every group: the equivariance of `F_H` and of the completion
sets under `Aut(G)`, the free action of `Aut(G)` on generating tuples, the commutation of
polynomials with constants with automorphisms (the reason why frame words compile the
constants), and the symmetrization of an exact map with the decoding identity. Part B, on
`A₅ = alternatingGroup (Fin 5)`: the words of the second derived subgroup vanish off the
generating tuples, `A₅` is not quasi-primal, and `A₅` has `2280` generating pairs.

Setting. `G` is a group, the host has `m` constraints over `n` variables with scopes
`W : Fin m → Fin 3 → Fin n` and `F_H = hostMap W` (`HostMap.lean`). For a constraint `j` and
values `u : {i // i ≠ j} → G` of the other outputs, `completion W j u` is the completion set
`L_j(u) = {F_H(z)_j | F_H(z)_i = u_i for all i ≠ j}`, and `target W j u` is the
unique-completion target `D(u)`: `g` if `L_j(u) = {g}`, and `1` otherwise. Automorphisms are
`σ : MulAut G`, acting on tuples coordinatewise (`σ ∘ u`). A word with constants is
`w : FreeGroup (α ⊕ G)`, with value `evalC x w = P(x)` (`FreeGroup.lift (Sum.elim x id)`);
`substConst c` replaces every constant `g` by a word `c g : FreeGroup β` in frame variables. On
`A₅` (product of `Equiv.Perm`, `(σ τ)(i) = σ(τ(i))`), `code f = ∑ f(i) 5^i`, `enc g` is the code
of `g`, `codeTab` lists the `60` codes in increasing order and `idx g` is the position of
`enc g` in it (the identity has index `59`); `mulI`, `invI` read the products and inverses of
indices from the tables `mulTab`, `invTab`; `commI` is the commutator of indices.
`wordsOf mul e a b` lists twenty positive words in two letters; `goodGen a b` says that the
values of these words at the indices `a`, `b` contain elements of orders `2`, `3` and `5`;
`maxD` lists the `21` maximal subgroups of `A₅` (five `A₄`, ten `S₃`, six `D₅`) with their
derived subgroups, as lists of indices.

Main results
1. Equivariance. `hostMap_map`, `hostMap_comp`: `F_H(σ ∘ z) = σ ∘ F_H(z)`.
2. Completion sets. `completion_comp`: `L_j(σ ∘ u) = σ(L_j(u))`; `ncard_completion_comp`:
   `|L_j(σ ∘ u)| = |L_j(u)|`; `completion_comp_eq_singleton`: `L_j(u) = {g}` gives
   `L_j(σ ∘ u) = {σ g}`; `target_eq`, `target_comp`: `D(σ ∘ u) = σ(D(u))` for every `u`.
3. Free action. `monoidHom_eq_of_eq_on`, `mulAut_eq_of_eq_on`: homomorphisms, or
   automorphisms, agreeing on a family whose range generates `G` are equal;
   `mulAut_eq_one_of_fix`: an automorphism fixing every coordinate of a generating tuple is the
   identity; `mulAut_unique`: a generating tuple `u = σ ∘ v` determines `σ`.
4. Polynomials. `lift_sum_elim_mulAut`: `FreeGroup.lift (Sum.elim (σ ∘ x) σ) w = σ(P(x))`;
   `evalC_map_mulAut`: the same with every constant `g` of `w` replaced by `σ g`;
   `lift_substConst`: if the frame words satisfy `c_g(v) = σ(g)`, the compiled constant-free
   word at `(y, v)` is `σ(P(σ⁻¹ ∘ y))`.
5. Symmetrization. `symmetrize_eq`: for `S` invariant under `Aut(G)`, `T` equivariant on `S`,
   `C` exact on `S` and any choice `s` of automorphisms, `s(u)(C(s(u)⁻¹ ∘ u)) = T(u)` on `S`;
   `decode`: if `u = σ ∘ v` with `u` generating, then `σ` is unique, `σ(D(v)) = D(u)`, and
   `L_j(v) = {g}` gives `L_j(u) = {σ g}`; `symmetrize_target`: the symmetrized decoder is `D`
   on the generating tuples with a unique completion.
6. Words in the second derived subgroup (`A₅`). `enc_mem`, `tab_check`: the code and index
   tables agree with Mathlib's `alternatingGroup`; `eq_top_of_orders`: a subgroup with
   elements of orders `2`, `3`, `5` is `A₅`; `eq_top_of_goodGen`; `pairB_check`,
   `cross_check`, `derived_check`: the three kernel checks; `closure_eq_top_of_commutator_ne_one`:
   if `[[a, b], [c, d]] ≠ 1` then `a, b, c, d` generate `A₅`; `map_derivedSeries_two`,
   `commutator_commutator_eq_bot`; `lift_eq_one_of_mem_derivedSeries`: if the coordinates of
   `u : Fin k → A₅` do not generate `A₅`, every `w` in the second derived subgroup of
   `FreeGroup (Fin k)` has `w(u) = 1`.
7. Not quasi-primal. `not_discriminator`: on a group with an element `a ≠ 1`, no constant-free
   ternary word is the discriminator; `not_discriminator_A₅`.
8. Generating pairs. `closure_pair_eq_top_iff`: `a, b` generate `A₅` iff
   `goodGen (idx a) (idx b)`; `ncard_generating_pairs`: `A₅` has `2280` generating pairs.

Comparison with the paper
- The tuple `u` is indexed by the outputs other than `j`, and sizes are `Set.ncard` (the size
  of an infinite set is `0`; the invariance holds in all cases). The target `D` is made total
  by the value `1` off the tuples with a unique completion; it is then equivariant on all
  tuples, and `symmetrize_eq` is stated for any invariant set and any equivariant target.
- Item 4 is the evaluation identity behind the frame words: the words `c_g` with
  `c_g(v) = σ_v(g)` enter `lift_substConst` as a hypothesis; their existence and size are not
  formalised.
- Item 6 follows the reduction of the paper: `H'' = 1` iff `[[a, b], [c, d]] = 1` for all
  `a, b, c, d ∈ H`, since `H'` is generated by the commutators. The criterion is checked pair
  by pair: every pair of indices commutes, or has words of orders `2`, `3` and `5` (it then
  generates `A₅`: the order of the subgroup is a multiple of `30`, and a subgroup of index `2`
  would be normal in the simple group `A₅`), or lies in a list of `maxD` all of whose entries
  are words in the pair (`pairB_check`). Two different lists contain a generating pair
  (`cross_check`), and inside one list the commutators lie in an abelian list (`derived_check`).
  That the lists are the maximal subgroups is not used, only the three checks.
- Item 7 uses any `a ≠ 1` instead of an involution: at `(1, 1, a)`, `(1, a, 1)` and `(1, a, a)`
  a word takes the values `a^γ`, `a^β` and `a^(β+γ)` (integer exponent sums of `z` and `y`),
  while the discriminator takes `a`, `1` and `1`.
- Item 8 gives the number `2280` of generating pairs; the `19` orbits of `Aut(A₅)` on them and
  the generating sub-tuples of at most `3` coordinates are not formalised.

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only.
The finite checks on `A₅` are kernel reductions (`decide +kernel`) on natural numbers: the
codes, the tables (`80` chunks of `270` bits for the products) and the lists of `maxD`; their
agreement with Mathlib's `alternatingGroup` is itself checked (`enc_mem`, `tab_check`). Not
formalised: the subdirect-product lemma for `A₅^N`, the existence and size of the frame words
`c_g`, the polynomial completeness of `A₅`, and the bound `O(m³(s + m) + m⁶)` on the size of
the straight-line programs.
-/

namespace Compilation

open HostMap
open scoped commutatorElement

/-! ## Part A. The host map and the completion sets -/

section Equivariance

variable {n m : ℕ} {G : Type*} [Group G]

/-- The host map commutes with every monoid homomorphism applied coordinatewise. -/
theorem hostMap_map {G' : Type*} [Group G'] (W : Fin m → Fin 3 → Fin n) (f : G →* G')
    (z : Fin n → G) : hostMap W (f ∘ z) = f ∘ hostMap W z := by
  funext j
  simp only [hostMap_apply, Function.comp_apply, map_mul]

/-- **Equivariance of the host map**: `F_H(σ ∘ z) = σ ∘ F_H(z)` for every `σ ∈ Aut(G)`. -/
theorem hostMap_comp (W : Fin m → Fin 3 → Fin n) (σ : MulAut G) (z : Fin n → G) :
    hostMap W (σ ∘ z) = σ ∘ hostMap W z :=
  hostMap_map W (σ : G →* G) z

/-- The completion set `L_j(u)`: the values `F_H(z)_j` over the points `z` whose other outputs
are `F_H(z)_i = u_i` (`i ≠ j`). -/
def completion (W : Fin m → Fin 3 → Fin n) (j : Fin m) (u : {i : Fin m // i ≠ j} → G) :
    Set G :=
  {g | ∃ z : Fin n → G, hostMap W z j = g ∧ ∀ i : {i : Fin m // i ≠ j}, hostMap W z i = u i}

/-- `σ` maps `L_j(u)` into `L_j(σ ∘ u)`. -/
theorem image_completion_subset (W : Fin m → Fin 3 → Fin n) (j : Fin m) (σ : MulAut G)
    (u : {i : Fin m // i ≠ j} → G) : σ '' completion W j u ⊆ completion W j (σ ∘ u) := by
  rintro _ ⟨g, ⟨z, hz, hu⟩, rfl⟩
  refine ⟨σ ∘ z, ?_, fun i => ?_⟩
  · rw [hostMap_comp, Function.comp_apply, hz]
  · rw [hostMap_comp, Function.comp_apply, Function.comp_apply, hu i]

/-- **The completion set is equivariant**: `L_j(σ ∘ u) = σ(L_j(u))`. -/
theorem completion_comp (W : Fin m → Fin 3 → Fin n) (j : Fin m) (σ : MulAut G)
    (u : {i : Fin m // i ≠ j} → G) : completion W j (σ ∘ u) = σ '' completion W j u := by
  refine Set.Subset.antisymm (fun g hg => ?_) (image_completion_subset W j σ u)
  have h := image_completion_subset W j σ⁻¹ (σ ∘ u) ⟨g, hg, rfl⟩
  have e : (⇑σ⁻¹ ∘ ⇑σ ∘ u) = u := by
    funext i
    simp only [Function.comp_apply, MulAut.inv_apply_self]
  rw [e] at h
  exact ⟨σ⁻¹ g, h, MulAut.apply_inv_self G σ g⟩

/-- The size of the completion set is invariant: `|L_j(σ ∘ u)| = |L_j(u)|`. -/
theorem ncard_completion_comp (W : Fin m → Fin 3 → Fin n) (j : Fin m) (σ : MulAut G)
    (u : {i : Fin m // i ≠ j} → G) :
    (completion W j (σ ∘ u)).ncard = (completion W j u).ncard := by
  rw [completion_comp, Set.ncard_image_of_injective _ σ.injective]

/-- A unique completion is transported: `L_j(u) = {g}` gives `L_j(σ ∘ u) = {σ g}`. -/
theorem completion_comp_eq_singleton {W : Fin m → Fin 3 → Fin n} {j : Fin m} (σ : MulAut G)
    {u : {i : Fin m // i ≠ j} → G} {g : G} (h : completion W j u = {g}) :
    completion W j (σ ∘ u) = {σ g} := by
  rw [completion_comp, h, Set.image_singleton]

open Classical in
/-- The unique-completion target `D(u)`: the value `g` if `L_j(u) = {g}`, and `1` otherwise. -/
noncomputable def target (W : Fin m → Fin 3 → Fin n) (j : Fin m)
    (u : {i : Fin m // i ≠ j} → G) : G :=
  if h : ∃ g, completion W j u = {g} then h.choose else 1

/-- `D(u) = g` when `L_j(u) = {g}`. -/
theorem target_eq {W : Fin m → Fin 3 → Fin n} {j : Fin m} {u : {i : Fin m // i ≠ j} → G}
    {g : G} (h : completion W j u = {g}) : target W j u = g := by
  have hex : ∃ g, completion W j u = {g} := ⟨g, h⟩
  rw [target, dite_eq_left hex]
  exact Set.singleton_eq_singleton_iff.mp (hex.choose_spec.symm.trans h)

/-- **The target is equivariant**: `D(σ ∘ u) = σ(D(u))` for every tuple `u`. -/
theorem target_comp (W : Fin m → Fin 3 → Fin n) (j : Fin m) (σ : MulAut G)
    (u : {i : Fin m // i ≠ j} → G) : target W j (σ ∘ u) = σ (target W j u) := by
  by_cases h : ∃ g, completion W j u = {g}
  · obtain ⟨g, hg⟩ := h
    rw [target_eq hg, target_eq (completion_comp_eq_singleton σ hg)]
  · have h' : ¬ ∃ g, completion W j (σ ∘ u) = {g} := by
      rintro ⟨g, hg⟩
      refine h ⟨σ⁻¹ g, ?_⟩
      have e : (⇑σ⁻¹ ∘ ⇑σ ∘ u) = u := by
        funext i
        simp only [Function.comp_apply, MulAut.inv_apply_self]
      rw [← completion_comp_eq_singleton σ⁻¹ hg, e]
    rw [target, dite_eq_right h', target, dite_eq_right h, map_one]

end Equivariance

/-! ## Free action on generating tuples -/

section Generators

variable {G : Type*} [Group G] {ι : Type*}

/-- Two monoid homomorphisms that agree on a family whose range generates `G` are equal. -/
theorem monoidHom_eq_of_eq_on {M : Type*} [Monoid M] {u : ι → G}
    (hu : Subgroup.closure (Set.range u) = ⊤) {f f' : G →* M} (h : ∀ i, f (u i) = f' (u i)) :
    f = f' :=
  MonoidHom.eq_of_eqOn_dense hu (by rintro _ ⟨i, rfl⟩; exact h i)

/-- Two automorphisms that agree on a generating family are equal. -/
theorem mulAut_eq_of_eq_on {u : ι → G} (hu : Subgroup.closure (Set.range u) = ⊤)
    {σ τ : MulAut G} (h : ∀ i, σ (u i) = τ (u i)) : σ = τ := by
  have e := monoidHom_eq_of_eq_on hu (f := (σ : G →* G)) (f' := (τ : G →* G)) h
  ext g
  exact DFunLike.congr_fun e g

/-- **The action on generating tuples is free**: an automorphism fixing every coordinate of a
generating tuple is the identity. -/
theorem mulAut_eq_one_of_fix {u : ι → G} (hu : Subgroup.closure (Set.range u) = ⊤)
    {σ : MulAut G} (h : ∀ i, σ (u i) = u i) : σ = 1 :=
  mulAut_eq_of_eq_on hu (τ := 1) h

/-- A generating tuple is a translate `σ ∘ v` for at most one automorphism `σ`. -/
theorem mulAut_unique {u v : ι → G} (hu : Subgroup.closure (Set.range u) = ⊤)
    {σ τ : MulAut G} (hσ : ⇑σ ∘ v = u) (hτ : ⇑τ ∘ v = u) : σ = τ := by
  have h : σ * τ⁻¹ = 1 := mulAut_eq_one_of_fix hu fun i => by
    have h1 : u i = τ (v i) := by rw [← hτ, Function.comp_apply]
    have h2 : u i = σ (v i) := by rw [← hσ, Function.comp_apply]
    rw [MulAut.mul_apply]
    nth_rewrite 1 [h1]
    rw [MulAut.inv_apply_self, ← h2]
  rw [← mul_inv_eq_one, h]

end Generators

/-! ## Polynomials with constants commute with automorphisms -/

section Polynomials

variable {G : Type*} [Group G] {α β : Type*}

/-- The evaluation `P(x)` of a word with constants `w : FreeGroup (α ⊕ G)` at `x : α → G`: the
variable `a` is sent to `x a` and the constant `g` to `g`. -/
def evalC (x : α → G) : FreeGroup (α ⊕ G) →* G :=
  FreeGroup.lift (Sum.elim x id)

/-- **Polynomials commute with automorphisms**: evaluating `w` with the variables at `σ ∘ x`
and every constant `g` read as `σ g` gives `σ(P(x))`. -/
theorem lift_sum_elim_mulAut (σ : MulAut G) (x : α → G) (w : FreeGroup (α ⊕ G)) :
    FreeGroup.lift (Sum.elim (⇑σ ∘ x) ⇑σ) w = σ (evalC x w) := by
  have e : FreeGroup.lift (Sum.elim (⇑σ ∘ x) ⇑σ) = (σ : G →* G).comp (evalC x) := by
    refine FreeGroup.ext_hom _ _ fun a => ?_
    rcases a with a | g <;> simp [evalC]
  rw [e]
  rfl

/-- The same with the constants replaced in the word: `P^σ(σ ∘ x) = σ(P(x))`, where `P^σ` is
`w` with every constant `g` replaced by `σ g`. -/
theorem evalC_map_mulAut (σ : MulAut G) (x : α → G) (w : FreeGroup (α ⊕ G)) :
    evalC (⇑σ ∘ x) (FreeGroup.map (Sum.map id ⇑σ) w) = σ (evalC x w) := by
  rw [← lift_sum_elim_mulAut]
  have e : (evalC (⇑σ ∘ x)).comp (FreeGroup.map (Sum.map id ⇑σ)) =
      FreeGroup.lift (Sum.elim (⇑σ ∘ x) ⇑σ) := by
    refine FreeGroup.ext_hom _ _ fun a => ?_
    rcases a with a | g <;> simp [evalC]
  exact DFunLike.congr_fun e w

/-- Substitution of frame words for the constants: the variable `a` stays `a`, and the constant
`g` becomes the word `c g` in the frame variables `β`. The result is constant-free. -/
def substConst (c : G → FreeGroup β) : FreeGroup (α ⊕ G) →* FreeGroup (α ⊕ β) :=
  FreeGroup.lift (Sum.elim (fun a => FreeGroup.of (Sum.inl a))
    fun g => FreeGroup.map Sum.inr (c g))

/-- **Compilation of the constants**: if the frame words evaluate at the frame values `v` to
`c_g(v) = σ(g)`, the compiled constant-free word evaluated at `(y, v)` is `σ(P(σ⁻¹ ∘ y))`. -/
theorem lift_substConst (c : G → FreeGroup β) (v : β → G) (σ : MulAut G)
    (hc : ∀ g, FreeGroup.lift v (c g) = σ g) (y : α → G) (w : FreeGroup (α ⊕ G)) :
    FreeGroup.lift (Sum.elim y v) (substConst c w) = σ (evalC (⇑σ⁻¹ ∘ y) w) := by
  rw [← lift_sum_elim_mulAut]
  have ey : (⇑σ ∘ ⇑σ⁻¹ ∘ y) = y := by
    funext a
    simp only [Function.comp_apply, MulAut.apply_inv_self]
  rw [ey]
  have hm : (FreeGroup.lift (Sum.elim y v)).comp (FreeGroup.map Sum.inr) = FreeGroup.lift v :=
    FreeGroup.ext_hom _ _ fun b => by simp
  have e : (FreeGroup.lift (Sum.elim y v)).comp (substConst c) =
      FreeGroup.lift (Sum.elim y ⇑σ) := by
    refine FreeGroup.ext_hom _ _ fun a => ?_
    rcases a with a | g
    · simp [substConst]
    · rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, Sum.elim_inr, ← hc g, ← hm]
      simp [substConst]
  exact DFunLike.congr_fun e w

end Polynomials

/-! ## Symmetrization and decoding -/

section Symmetrization

variable {G : Type*} [Group G] {ι : Type*}

/-- **Symmetrization**: let `S` be a set of tuples invariant under `Aut(G)`, `T` a target
equivariant on `S`, `C` any map exact on `S` and `s` any choice of an automorphism for each
tuple. Then `u ↦ s(u)(C(s(u)⁻¹ ∘ u))` agrees with `T` on `S`. -/
theorem symmetrize_eq (S : Set (ι → G)) (hS : ∀ σ : MulAut G, ∀ u ∈ S, ⇑σ ∘ u ∈ S)
    (T : (ι → G) → G) (hT : ∀ σ : MulAut G, ∀ u ∈ S, T (⇑σ ∘ u) = σ (T u))
    (C : (ι → G) → G) (hC : ∀ u ∈ S, C u = T u) (s : (ι → G) → MulAut G) {u : ι → G}
    (hu : u ∈ S) : s u (C (⇑(s u)⁻¹ ∘ u)) = T u := by
  rw [hC _ (hS _ u hu), hT _ u hu, MulAut.apply_inv_self]

variable {n m : ℕ}

/-- **Decoding identity**: if `u = σ ∘ v` with `u` generating, then `σ` is the only such
automorphism and `σ(D(v)) = D(u)`; a unique completion `L_j(v) = {g}` gives `L_j(u) = {σ g}`. -/
theorem decode (W : Fin m → Fin 3 → Fin n) (j : Fin m) {u v : {i : Fin m // i ≠ j} → G}
    (hu : Subgroup.closure (Set.range u) = ⊤) {σ : MulAut G} (hσ : ⇑σ ∘ v = u) :
    (∀ τ : MulAut G, ⇑τ ∘ v = u → τ = σ) ∧ σ (target W j v) = target W j u ∧
      ∀ g, completion W j v = {g} → completion W j u = {σ g} :=
  ⟨fun _ hτ => mulAut_unique hu hτ hσ, by rw [← hσ, target_comp],
    fun _ hg => hσ ▸ completion_comp_eq_singleton σ hg⟩

/-- The symmetrized decoder for the unique-completion target: on the generating tuples with a
unique completion, `u ↦ s(u)(C(s(u)⁻¹ ∘ u))` is `D(u)` for every `C` exact there and every
choice `s`. -/
theorem symmetrize_target (W : Fin m → Fin 3 → Fin n) (j : Fin m)
    (C : ({i : Fin m // i ≠ j} → G) → G)
    (hC : ∀ u, Subgroup.closure (Set.range u) = ⊤ → (∃ g, completion W j u = {g}) →
      C u = target W j u)
    (s : ({i : Fin m // i ≠ j} → G) → MulAut G) {u : {i : Fin m // i ≠ j} → G}
    (hu : Subgroup.closure (Set.range u) = ⊤) (hL : ∃ g, completion W j u = {g}) :
    s u (C (⇑(s u)⁻¹ ∘ u)) = target W j u := by
  refine symmetrize_eq {u | Subgroup.closure (Set.range u) = ⊤ ∧ ∃ g, completion W j u = {g}}
    (fun σ u hu' => ⟨?_, ?_⟩) (target W j) (fun σ u _ => target_comp W j σ u) C
    (fun u hu' => hC u hu'.1 hu'.2) s ⟨hu, hL⟩
  · have e : Subgroup.closure (⇑σ '' Set.range u) =
        (Subgroup.closure (Set.range u)).map (σ : G →* G) :=
      (MonoidHom.map_closure (σ : G →* G) _).symm
    rw [Set.range_comp, e, hu'.1]
    exact Subgroup.map_top_of_surjective _ σ.surjective
  · obtain ⟨g, hg⟩ := hu'.2
    exact ⟨σ g, completion_comp_eq_singleton σ hg⟩

end Symmetrization

/-! ## Part B. `A₅`: codes, the multiplication table and the finite checks -/

section Codes

/-- The alternating group `A₅`. -/
abbrev A₅ := alternatingGroup (Fin 5)

/-- The code `f(0) + 5 f(1) + 25 f(2) + 125 f(3) + 625 f(4)` of a map `f : Fin 5 → Fin 5`. -/
def code (f : Fin 5 → Fin 5) : ℕ :=
  (f 0 : ℕ) + 5 * ((f 1 : ℕ) + 5 * ((f 2 : ℕ) + 5 * ((f 3 : ℕ) + 5 * (f 4 : ℕ))))

/-- The base-`5` digit `i` of `c`. -/
def dig (c i : ℕ) : ℕ := c / 5 ^ i % 5

/-- The number with base-`5` digits `d 0, …, d 4`. -/
def ofDig (d : ℕ → ℕ) : ℕ := d 0 + 5 * (d 1 + 5 * (d 2 + 5 * (d 3 + 5 * d 4)))

/-- The product of codes: `(f g)(i) = f(g(i))`. -/
def mulC (c d : ℕ) : ℕ := ofDig fun i => dig c (dig d i)

/-- The position of the digit `i` in `c`. -/
def posC (c i : ℕ) : ℕ :=
  if dig c 0 = i then 0 else if dig c 1 = i then 1 else if dig c 2 = i then 2
  else if dig c 3 = i then 3 else 4

/-- The inverse of a code. -/
def invC (c : ℕ) : ℕ := ofDig (posC c)

/-- The five digits of a code. -/
theorem dig_code_lit (f : Fin 5 → Fin 5) :
    dig (code f) 0 = f 0 ∧ dig (code f) 1 = f 1 ∧ dig (code f) 2 = f 2 ∧
      dig (code f) 3 = f 3 ∧ dig (code f) 4 = f 4 := by
  have h0 := (f 0).isLt
  have h1 := (f 1).isLt
  have h2 := (f 2).isLt
  have h3 := (f 3).isLt
  have h4 := (f 4).isLt
  simp only [dig, code]
  omega

/-- The digits of a code are the values. -/
theorem dig_code (f : Fin 5 → Fin 5) (i : Fin 5) : dig (code f) i = f i := by
  obtain ⟨d0, d1, d2, d3, d4⟩ := dig_code_lit f
  fin_cases i
  exacts [d0, d1, d2, d3, d4]

/-- The code of a composite is the product of the codes. -/
theorem code_comp (f g : Fin 5 → Fin 5) : code (f ∘ g) = mulC (code f) (code g) := by
  obtain ⟨d0, d1, d2, d3, d4⟩ := dig_code_lit g
  simp only [mulC, ofDig, d0, d1, d2, d3, d4, dig_code]
  rfl

/-- The positions in the code of a permutation are the values of the inverse. -/
theorem posC_code (σ : Equiv.Perm (Fin 5)) (i : Fin 5) : posC (code σ) i = (σ.symm i : ℕ) := by
  obtain ⟨j, rfl⟩ := σ.surjective i
  obtain ⟨d0, d1, d2, d3, -⟩ := dig_code_lit σ
  rw [Equiv.symm_apply_apply, posC, d0, d1, d2, d3]
  fin_cases j <;> simp [Fin.val_inj, σ.injective.eq_iff]

/-- The code of the inverse permutation is the inverse code. -/
theorem code_symm (σ : Equiv.Perm (Fin 5)) : code σ.symm = invC (code σ) := by
  have p0 : posC (code σ) 0 = σ.symm 0 := posC_code σ 0
  have p1 : posC (code σ) 1 = σ.symm 1 := posC_code σ 1
  have p2 : posC (code σ) 2 = σ.symm 2 := posC_code σ 2
  have p3 : posC (code σ) 3 = σ.symm 3 := posC_code σ 3
  have p4 : posC (code σ) 4 = σ.symm 4 := posC_code σ 4
  simp only [invC, ofDig]
  rw [p0, p1, p2, p3, p4]
  rfl

/-- The code is injective. -/
theorem code_injective : Function.Injective code := fun f g h => by
  funext i
  exact Fin.ext (by rw [← dig_code f i, h, dig_code])

/-- The code of an element of `A₅`. -/
def enc (g : A₅) : ℕ := code (g : Equiv.Perm (Fin 5))

/-- The code of a product in `A₅` is the product of the codes. -/
theorem enc_mul (a b : A₅) : enc (a * b) = mulC (enc a) (enc b) := by
  rw [enc, Subgroup.coe_mul, Equiv.Perm.coe_mul, code_comp]
  rfl

/-- The code of an inverse in `A₅` is the inverse code. -/
theorem enc_inv (a : A₅) : enc a⁻¹ = invC (enc a) := by
  rw [enc, Subgroup.coe_inv, Equiv.Perm.inv_def, code_symm]
  rfl

/-- Elements of `A₅` are determined by their codes. -/
theorem enc_injective : Function.Injective enc := fun _ _ h =>
  Subtype.ext (Equiv.ext (congrFun (code_injective h)))

/-- The codes of the `60` elements of `A₅`, in increasing order. -/
def codeTab : List ℕ :=
  [194, 222, 238, 298, 334, 366, 414, 446, 482, 542, 558, 586, 698, 714, 742, 894, 970, 978, 1022,
   1054, 1110, 1138, 1190, 1202, 1294, 1346, 1358, 1398, 1454, 1490, 1634, 1670, 1726, 1766, 1778,
   1830, 1922, 1934, 1986, 2014, 2070, 2102, 2146, 2154, 2230, 2382, 2410, 2426, 2538, 2566, 2582,
   2642, 2678, 2710, 2758, 2790, 2826, 2886, 2902, 2930]

/-- Every element of `A₅` has its code in `codeTab`. -/
theorem enc_mem (g : A₅) : enc g ∈ codeTab := by
  revert g
  decide +kernel

/-- The index of an element of `A₅`: the position of its code in `codeTab`. -/
def idx (g : A₅) : ℕ := codeTab.idxOf (enc g)

/-- The code at the index `i`. -/
def codeAt (i : ℕ) : ℕ := codeTab.getD i 0

/-- Indices are below `60`. -/
theorem idx_lt (g : A₅) : idx g < 60 :=
  List.idxOf_lt_length_iff.mpr (enc_mem g)

/-- The code at the index of `g` is the code of `g`. -/
theorem codeAt_idx (g : A₅) : codeAt (idx g) = enc g := by
  rw [codeAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (idx_lt g), Option.getD_some]
  exact List.getElem_idxOf (idx_lt g)

/-- Elements of `A₅` are determined by their indices. -/
theorem idx_injective : Function.Injective idx := fun a b h =>
  enc_injective (by rw [← codeAt_idx a, h, codeAt_idx])

/-- The `80` chunks of the multiplication table, `45` entries of `6` bits each. -/
def tabChunks : List ℕ :=
  [452177415016558922737595998838421813410306060873951834506540567231248094067924667,
   1355575578190772118344947355188074741938476318149287974097037373906511129576522574,
   903877187580878025692366394382188355707023805125473986901782493598384199346584168,
   59293822372468232415224735193480287744869886549781113341347512782414339239975075,
   813993231949222131833861673576602773857425750742310178976821859257525481626852334,
   1174896843288551472327606790340955763803165244699313036708242766066860057914607257,
   1174893052491888262957842935518941780516643543712553165006263890478381249280518892,
   150089409137269891114043401633705554600690994892095090008247521671526747565120494,
   1174896496945773548300779921538083088512899916779398774522532584394799059903409719,
   994671623965652477288238477346090891376912885028935912362689365234338539716102502,
   452178219046351828206050875526463256427702592028189391157021667508310249761269791,
   239973127977232369444815018080831364851972564260952821170090225524306136559080918,
   1536712313878436779101651676572836030163556798409428143292275237482031156871424031,
   813992889063431831270897912498971913241601811578960974973895056037390283244244145,
   813991045720505141761097234585863345656458236241648065900458263794644646048962723,
   330768257073423651728038143279070023701813769648826475279384212607098937575860255,
   91274150020007512905323201061843088868739800481794832243176895008524467799518063,
   1294416099976891866167496057320118515401708013484930551967080103079572685835993217,
   1294413922695467374843744935559728955742938168535510420264859583980944183081191782,
   421109296429002194708732685975111607099682032382456114446565826593910959224843119,
   723197526671117275601248528288994685463209533522872752967737917176779191867911929,
   1385666358147068362569028233975716657410922588912560052853076828701004090115471133,
   181161320276518609173669141953498440485512892281648293521176344300967367892974378,
   510993015268964673039599953446895294376960466925523882871166525648537223968101003,
   1085013343603780506402120283323747627113866415152902121737480570264011288835926241,
   723197874753135285653942921687126020067225760561846295765335460495771244649937512,
   723194083957362065471527416882144802706099330166598611880647742483064960285276064,
   601788602033766331738418619887489229345732563774191877101734173656199957193566433,
   1445916608600331922869038531285227941769340581189990717283191295401284867112483626,
   933967278300287094857151601574144179813179453183715296974827695374201559240883509,
   91276443841478776643579061754282063780541439173084606875472785914773329599670497,
   691671864946104373556143386135511128851171652439413634807248091595145001573048839,
   478444741902656672710055774235000474523583262357406234092952927778178040577658,
   1414390489213747129753749746395290781973285655089684873968012742416383961832632581,
   571699320816441009726226762728147673867021371466946961239874106101072866631899556,
   782012904301682916536837928831552712249039915173043273974429705581957023222031703,
   362294261674565865768975730512415960921643273130715750704374244954055565599505325,
   1113737133512542900739941344621196258015981473684767450438078019844128446783485008,
   1113732084497284466024085037656794405789367064680422811090365183573952889862916585,
   872808491066484575235656595272146647217812012021711268204997353589619756447497133,
   1113736329505960951372038568931676583112257713458298610437468574913495945630141811,
   662947276230109864392875069419410380933392340552525328446176056610319414950800108,
   479482078335700354009244050563522236539775495299657606848610272575720670442770,
   962692209906447053566523862743930334495090446564779036629598052644246021190755017,
   1476008535456853995896975262696487689080499468326692851733099387353128816797365522,
   362293920528905635379066667645315856976088159147607904916241632680766715091709495,
   362292308752489013909055603109963611465295419708758332349987398828930070602671447,
   1053487339002638335849746987942168993344931651952652690738892039727038822207534354,
   30570371598424729700646787185494747785682470399059540684001044879622127725459554,
   842717131442365670275664812466462459136194361053577481909426679722949117683458567,
   842715185727451246991703304083829221551775352002620686714388719015229607634900506,
   1143828378358216878830441530638210576742799914686282329906073653713850843856517218,
   391017247576746310764203290390767732147081374786718139503198534052932648106954230,
   1053486534989517479478873492353480618882148053675446483118918617094722950321218772,
   120000352281914812239911244091351065758236413249517939527288052439733856177342299,
   1233712097198179357161213147085336386994081484055140061067916357566630232850477642,
   753289453527639355289139984155578838115323129655112380798829346492565519274177941,
   391018051595584402563788180064889981538451225324732726031177248889490104855685151,
   391016217192925049505387785228104120866096896508071586140451962298968428917097425,
   1324507683962981015860031813525561653849902592397454037734816366455742641175623061,
   1504731521359034440892202822574839460305937569982695240531923676452005899304814427,
   482268309765760898965320356720488123547665800752362226917174272017577991088348859,
   30571407199986138091562342896835488324755115717686646691353340779152552353166741,
   1414390946875319057677852230702063668629011661997774276935272962965795047622328643,
   59293357500605174695874347063846519011120572055061929482825333978499210232908459,
   962691520679220933861918501541634725707772002658331803910359319059760393680097931,
   510994284174948371174210043870701098411235048011549001055754660965452089385395800,
   1504731986230897600658546773398105252026879924731403916102454576952607069271311507,
   421109174433268383792140021802027479458240261923420273953106626004776597791836126,
   782012785777000287844577936694515747572460929208356866521564711220109322018182614,
   782010149085958608439686585007454523220854786598628179160236057845449139319330524,
   1595527572995699259357365439838330518882701033073717892769354585841719477596456926,
   782012439429819800259058269763507794113714427960508869498817351142050176068393511,
   601787566454101292805209623699650875146208569537979742176011310387587803819677859,
   59295315640422173687894525014975999131913834914264405310993834875378139800081423,
   1685411291835661737688137056285456329133982602442575623931197289694498866590417350,
   1143828256362483031059930024798260735764371309590538238268560004229282273036407823,
   421108831551880646787869058852531897010897496088004804787217001190639547347819502,
   421108142314575487242940884074376088360669479127723080054430431161712536087774355,
   1776206420931853019971360181483694987983823807830449278040491276777291667607196687]

/-- The multiplication table: the entry `60 i + j` is the index of the product. -/
def mulTab : ℕ := tabChunks.foldr (fun c acc => Nat.lor c (Nat.shiftLeft acc 270)) 0

/-- The table of inverses. -/
def invTab : ℕ :=
  Nat.lor 696367007405158653008056385184203967523863550135468992
    (Nat.shiftLeft 1434439819041866123416131096392616138665275861087159560 180)

/-- The product of indices, read from the table. -/
def mulI (i j : ℕ) : ℕ := Nat.land (Nat.shiftRight mulTab (6 * (60 * i + j))) 63

/-- The inverse of an index, read from the table. -/
def invI (i : ℕ) : ℕ := Nat.land (Nat.shiftRight invTab (6 * i)) 63

/-- The tables agree with the codes (kernel check on the `60` indices and `3600` pairs). -/
theorem tab_check : (List.range 60).all (fun i => codeTab.idxOf (codeAt i) == i &&
    invI i < 60 && codeAt (invI i) == invC (codeAt i) && (List.range 60).all fun j =>
      mulI i j < 60 && codeAt (mulI i j) == mulC (codeAt i) (codeAt j)) = true := by
  decide +kernel

/-- The table entries are the products, inverses and positions of the codes. -/
theorem tab_spec (i : ℕ) (hi : i < 60) : codeTab.idxOf (codeAt i) = i ∧ invI i < 60 ∧
    codeAt (invI i) = invC (codeAt i) ∧ ∀ j < 60,
      mulI i j < 60 ∧ codeAt (mulI i j) = mulC (codeAt i) (codeAt j) := by
  have h := List.all_eq_true.mp tab_check i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- An index below `60` carrying the code of `g` is the index of `g`. -/
theorem idx_of_codeAt {g : A₅} {i : ℕ} (hi : i < 60) (h : codeAt i = enc g) : idx g = i := by
  rw [idx, ← h, (tab_spec i hi).1]

/-- The index of a product is read from the table. -/
theorem idx_mul (a b : A₅) : idx (a * b) = mulI (idx a) (idx b) := by
  have h := (tab_spec _ (idx_lt a)).2.2.2 _ (idx_lt b)
  refine idx_of_codeAt h.1 ?_
  rw [h.2, codeAt_idx, codeAt_idx, enc_mul]

/-- The index of an inverse is read from the table. -/
theorem idx_inv (a : A₅) : idx a⁻¹ = invI (idx a) := by
  have h := tab_spec _ (idx_lt a)
  refine idx_of_codeAt h.2.1 ?_
  rw [h.2.2.1, codeAt_idx, enc_inv]

/-- The identity has index `59`. -/
theorem idx_one : idx 1 = 59 := by
  decide +kernel

/-- The index of a commutator. -/
def commI (a b : ℕ) : ℕ := mulI (mulI (mulI a b) (invI a)) (invI b)

/-- The index of a commutator is read from the tables. -/
theorem idx_commutator (a b : A₅) : idx ⁅a, b⁆ = commI (idx a) (idx b) := by
  rw [commutatorElement_def, idx_mul, idx_mul, idx_mul, idx_inv, idx_inv, commI]

end Codes

/-! ## Words in two letters and generation of `A₅` -/

section Words

/-- Twenty positive words in two letters `a`, `b`, for a multiplication `mul` with unit `e`. -/
def wordsOf {M : Type*} (mul : M → M → M) (e a b : M) : List M :=
  [e, a, b, mul a b, mul b a, mul (mul a b) a, mul (mul (mul (mul a b) a) a) b,
    mul (mul (mul a a) b) b, mul (mul (mul (mul a b) b) a) b, mul (mul b a) b,
    mul (mul (mul a b) a) b, mul (mul (mul (mul b a) a) b) a, mul (mul (mul (mul b a) b) b) a,
    mul (mul (mul a b) b) a, mul (mul a a) a, mul (mul a a) b, mul (mul a b) b,
    mul (mul (mul b a) b) a, mul (mul (mul (mul a b) a) b) a, mul (mul (mul (mul a a) b) a) b]

/-- The words commute with a multiplicative map. -/
theorem wordsOf_map {M N : Type*} (mul : M → M → M) (mul' : N → N → N) (φ : M → N)
    (hφ : ∀ x y, φ (mul x y) = mul' (φ x) (φ y)) (e a b : M) :
    (wordsOf mul e a b).map φ = wordsOf mul' (φ e) (φ a) (φ b) := by
  simp only [wordsOf, List.map_cons, List.map_nil, hφ]

/-- The words in `a, b ∈ H` lie in `H`. -/
theorem mem_of_mem_wordsOf {H : Subgroup A₅} {a b : A₅} (ha : a ∈ H) (hb : b ∈ H) {x : A₅}
    (hx : x ∈ wordsOf (· * ·) 1 a b) : x ∈ H := by
  simp only [wordsOf, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply_rules [mul_mem, one_mem]

/-- The words at the indices are the indices of the words. -/
theorem wordsOf_idx (a b : A₅) :
    wordsOf mulI 59 (idx a) (idx b) = (wordsOf (· * ·) 1 a b).map idx := by
  rw [wordsOf_map _ mulI idx idx_mul, idx_one]

/-- `x` has order `2`, read from the table. -/
def ord2 (x : ℕ) : Bool := x != 59 && mulI x x == 59

/-- `x` has order `3`, read from the table. -/
def ord3 (x : ℕ) : Bool := x != 59 && mulI (mulI x x) x == 59

/-- `x` has order `5`, read from the table. -/
def ord5 (x : ℕ) : Bool := x != 59 && mulI (mulI (mulI (mulI x x) x) x) x == 59

/-- An index other than `59` is not the identity. -/
theorem ne_one_of_idx {g : A₅} (h : idx g ≠ 59) : g ≠ 1 := by
  rintro rfl
  exact h idx_one

/-- The index `59` is the identity. -/
theorem eq_one_of_idx {g : A₅} (h : idx g = 59) : g = 1 :=
  idx_injective (h.trans idx_one.symm)

/-- `ord2` gives order `2`. -/
theorem orderOf_eq_two {g : A₅} (h : ord2 (idx g) = true) : orderOf g = 2 := by
  simp only [ord2, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  refine orderOf_eq_prime (eq_one_of_idx ?_) (ne_one_of_idx h.1)
  rw [pow_two, idx_mul, h.2]

/-- `ord3` gives order `3`. -/
theorem orderOf_eq_three {g : A₅} (h : ord3 (idx g) = true) : orderOf g = 3 := by
  simp only [ord3, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine orderOf_eq_prime (eq_one_of_idx ?_) (ne_one_of_idx h.1)
  rw [pow_three', idx_mul, idx_mul, h.2]

/-- `ord5` gives order `5`. -/
theorem orderOf_eq_five {g : A₅} (h : ord5 (idx g) = true) : orderOf g = 5 := by
  simp only [ord5, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine orderOf_eq_prime (eq_one_of_idx ?_) (ne_one_of_idx h.1)
  have e : g ^ 5 = g * g * g * g * g := by simp only [pow_succ, pow_zero, one_mul]
  rw [e, idx_mul, idx_mul, idx_mul, idx_mul, h.2]

/-- `|A₅| = 60`. -/
theorem natCard_A₅ : Nat.card A₅ = 60 := by
  rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
  rfl

/-- A subgroup of `A₅` containing elements of orders `2`, `3` and `5` is `A₅`: its order is a
multiple of `30`, and a subgroup of index `2` would be normal. -/
theorem eq_top_of_orders {H : Subgroup A₅} {x y z : A₅} (hx : x ∈ H) (hy : y ∈ H)
    (hz : z ∈ H) (h2 : orderOf x = 2) (h3 : orderOf y = 3) (h5 : orderOf z = 5) : H = ⊤ := by
  have d2 := H.orderOf_dvd_natCard hx
  have d3 := H.orderOf_dvd_natCard hy
  have d5 := H.orderOf_dvd_natCard hz
  rw [h2] at d2
  rw [h3] at d3
  rw [h5] at d5
  have hle : Nat.card H ≤ 60 := by
    rw [← natCard_A₅]
    exact Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card H)
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hc : Nat.card H = 30 ∨ Nat.card H = 60 := by omega
  rcases hc with hc | hc
  · have hi : H.index = 2 := by
      have e := H.index_mul_card
      rw [hc, natCard_A₅] at e
      omega
    have := Subgroup.normal_of_index_eq_two hi
    have := alternatingGroup.isSimpleGroup (α := Fin 5) (by simp)
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H with hb | ht
    · rw [hb, Subgroup.card_bot] at hc
      omega
    · exact ht
  · exact Subgroup.eq_top_of_card_eq H (hc.trans natCard_A₅.symm)

/-- The words of `a`, `b` contain elements of orders `2`, `3` and `5`, read from the table. -/
def goodGen (a b : ℕ) : Bool :=
  (wordsOf mulI 59 a b).any ord2 && (wordsOf mulI 59 a b).any ord3 &&
    (wordsOf mulI 59 a b).any ord5

/-- A subgroup containing a pair that passes `goodGen` is `A₅`. -/
theorem eq_top_of_goodGen {a b : A₅} {H : Subgroup A₅} (ha : a ∈ H) (hb : b ∈ H)
    (h : goodGen (idx a) (idx b) = true) : H = ⊤ := by
  simp only [goodGen, Bool.and_eq_true, List.any_eq_true, wordsOf_idx, List.mem_map] at h
  obtain ⟨⟨⟨_, ⟨x, hx, rfl⟩, ox⟩, _, ⟨y, hy, rfl⟩, oy⟩,
    _, ⟨z, hz, rfl⟩, oz⟩ := h
  exact eq_top_of_orders (mem_of_mem_wordsOf ha hb hx) (mem_of_mem_wordsOf ha hb hy)
    (mem_of_mem_wordsOf ha hb hz) (orderOf_eq_two ox) (orderOf_eq_three oy) (orderOf_eq_five oz)

end Words

/-! ## The maximal subgroups of `A₅` and the commutator criterion -/

section Maximal

/-- The `21` maximal subgroups of `A₅` with their derived subgroups, as lists of indices:
the five point stabilizers `A₄` (derived subgroup `V₄`), the ten stabilizers `S₃` of a pair of
points (derived subgroup `C₃`) and the six normalizers `D₅` of a subgroup of order `5` (derived
subgroup `C₅`). -/
def maxD : List (List ℕ × List ℕ) :=
  [([16, 20, 22, 29, 31, 35, 40, 44, 46, 53, 55, 59], [16, 29, 46, 59]),
   ([4, 8, 10, 26, 30, 35, 37, 44, 45, 50, 54, 59], [4, 26, 45, 59]),
   ([0, 7, 10, 12, 19, 22, 37, 40, 47, 49, 52, 59], [0, 12, 47, 59]),
   ([6, 7, 8, 18, 19, 20, 30, 31, 32, 57, 58, 59], [6, 18, 32, 59]),
   ([48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59], [48, 51, 56, 59]),
   ([32, 35, 44, 47, 56, 59], [35, 44, 59]),
   ([18, 22, 40, 45, 51, 59], [22, 40, 59]),
   ([12, 20, 26, 31, 48, 59], [20, 31, 59]),
   ([0, 4, 6, 53, 55, 59], [53, 55, 59]),
   ([6, 10, 37, 46, 48, 59], [10, 37, 59]),
   ([0, 8, 29, 30, 51, 59], [8, 30, 59]),
   ([12, 16, 18, 50, 54, 59], [50, 54, 59]),
   ([4, 7, 16, 19, 56, 59], [7, 19, 59]),
   ([26, 29, 32, 49, 52, 59], [49, 52, 59]),
   ([45, 46, 47, 57, 58, 59], [57, 58, 59]),
   ([0, 11, 14, 16, 27, 32, 43, 45, 48, 59], [11, 14, 27, 43, 59]),
   ([1, 6, 12, 15, 29, 34, 38, 45, 56, 59], [1, 15, 34, 38, 59]),
   ([0, 3, 13, 18, 26, 33, 41, 46, 56, 59], [3, 13, 33, 41, 59]),
   ([5, 6, 16, 21, 26, 28, 36, 47, 51, 59], [5, 21, 28, 36, 59]),
   ([2, 4, 12, 23, 24, 32, 42, 46, 51, 59], [2, 23, 24, 42, 59]),
   ([4, 9, 17, 18, 25, 29, 39, 47, 48, 59], [9, 17, 25, 39, 59])]

/-- Every element of `M` is one of the twenty words in `a`, `b`. -/
def coverB (M : List ℕ) (a b : ℕ) : Bool := M.all fun g => (wordsOf mulI 59 a b).contains g

/-- The certificate of a pair: it commutes, or it passes `goodGen`, or it lies in a maximal
subgroup all of whose elements are words in the pair. -/
def pairB (a b : ℕ) : Bool :=
  mulI a b == mulI b a || goodGen a b ||
    maxD.any fun p => p.1.contains a && p.1.contains b && coverB p.1 a b

/-- Every pair of elements of `A₅` has a certificate (`3600` pairs, checked by the kernel). -/
theorem pairB_check : (List.range 60).all (fun a => (List.range 60).all (pairB a)) = true := by
  decide +kernel

/-- Two different maximal subgroups contain a pair passing `goodGen`. -/
theorem cross_check :
    maxD.all (fun p => maxD.all fun q => p == q || p.1.any fun x => q.1.any (goodGen x)) =
      true := by
  decide +kernel

/-- In each maximal subgroup the commutators lie in the derived subgroup, which is abelian. -/
theorem derived_check : maxD.all (fun p =>
    (p.1.all fun a => p.1.all fun b => p.2.contains (commI a b)) &&
      p.2.all fun x => p.2.all fun y => mulI x y == mulI y x) = true := by
  decide +kernel

/-- The three cases for a pair `a, b ∈ A₅`. -/
theorem pair_cases (a b : A₅) : a * b = b * a ∨ goodGen (idx a) (idx b) = true ∨
    ∃ p ∈ maxD, idx a ∈ p.1 ∧ idx b ∈ p.1 ∧
      ∀ g ∈ p.1, ∃ x ∈ wordsOf (· * ·) 1 a b, idx x = g := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp pairB_check (idx a)
    (List.mem_range.mpr (idx_lt a))) (idx b) (List.mem_range.mpr (idx_lt b))
  simp only [pairB, coverB, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true,
    List.contains_iff_mem, List.all_eq_true, wordsOf_idx, List.mem_map] at h
  rcases h with (h | h) | ⟨p, hp, ⟨ha, hb⟩, hc⟩
  · left
    exact idx_injective (by rw [idx_mul, idx_mul, h])
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨p, hp, ha, hb, hc⟩)

/-- A subgroup containing the elements of two different maximal subgroups is `A₅`. -/
theorem eq_top_of_two_max {p q : List ℕ × List ℕ} (hp : p ∈ maxD) (hq : q ∈ maxD)
    (hpq : p ≠ q) {H : Subgroup A₅} (hpH : ∀ g ∈ p.1, ∃ x ∈ H, idx x = g)
    (hqH : ∀ g ∈ q.1, ∃ x ∈ H, idx x = g) : H = ⊤ := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp cross_check p hp) q hq
  simp only [Bool.or_eq_true, beq_iff_eq, hpq, false_or, List.any_eq_true] at h
  obtain ⟨_, hx, _, hy, h⟩ := h
  obtain ⟨x, hxH, rfl⟩ := hpH _ hx
  obtain ⟨y, hyH, rfl⟩ := hqH _ hy
  exact eq_top_of_goodGen hxH hyH h

/-- In a maximal subgroup, any two commutators commute. -/
theorem commutator_commutator_of_max {p : List ℕ × List ℕ} (hp : p ∈ maxD) {a b c d : A₅}
    (ha : idx a ∈ p.1) (hb : idx b ∈ p.1) (hc : idx c ∈ p.1) (hd : idx d ∈ p.1) :
    ⁅⁅a, b⁆, ⁅c, d⁆⁆ = 1 := by
  have h := List.all_eq_true.mp derived_check p hp
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, beq_iff_eq] at h
  have e := h.2 _ (h.1 _ ha _ hb) _ (h.1 _ hc _ hd)
  rw [commutatorElement_eq_one_iff_mul_comm]
  exact idx_injective (by rw [idx_mul, idx_mul, idx_commutator, idx_commutator, e])

/-- **The commutator criterion on `A₅`**: if `[[a, b], [c, d]] ≠ 1`, then `a, b, c, d`
generate `A₅`. -/
theorem closure_eq_top_of_commutator_ne_one {a b c d : A₅}
    (h : ⁅⁅a, b⁆, ⁅c, d⁆⁆ ≠ 1) : Subgroup.closure {a, b, c, d} = ⊤ := by
  set K := Subgroup.closure ({a, b, c, d} : Set A₅)
  have ha : a ∈ K := Subgroup.subset_closure (by simp)
  have hb : b ∈ K := Subgroup.subset_closure (by simp)
  have hc : c ∈ K := Subgroup.subset_closure (by simp)
  have hd : d ∈ K := Subgroup.subset_closure (by simp)
  rcases pair_cases a b with e | g | ⟨p, hp, hpa, hpb, hpw⟩
  · rw [commutatorElement_eq_one_iff_mul_comm.mpr e, commutatorElement_one_left] at h
    exact absurd rfl h
  · exact eq_top_of_goodGen ha hb g
  rcases pair_cases c d with e | g | ⟨q, hq, hqc, hqd, hqw⟩
  · rw [commutatorElement_eq_one_iff_mul_comm.mpr e, commutatorElement_one_right] at h
    exact absurd rfl h
  · exact eq_top_of_goodGen hc hd g
  by_cases hpq : p = q
  · subst hpq
    exact absurd (commutator_commutator_of_max hp hpa hpb hqc hqd) h
  · refine eq_top_of_two_max hp hq hpq (fun g hg => ?_) (fun g hg => ?_)
    · obtain ⟨x, hx, rfl⟩ := hpw g hg
      exact ⟨x, mem_of_mem_wordsOf ha hb hx, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := hqw g hg
      exact ⟨x, mem_of_mem_wordsOf hc hd hx, rfl⟩

end Maximal

/-! ## Words in the second derived subgroup -/

section Derived

variable {F G : Type*} [Group F] [Group G]

/-- The image of the second derived subgroup is `[[R, R], [R, R]]`, `R` the range. -/
theorem map_derivedSeries_two (f : F →* G) :
    (derivedSeries F 2).map f = ⁅⁅f.range, f.range⁆, ⁅f.range, f.range⁆⁆ := by
  have h1 : (derivedSeries F 1).map f = ⁅f.range, f.range⁆ := by
    rw [derivedSeries_succ, derivedSeries_zero, Subgroup.map_commutator,
      ← MonoidHom.range_eq_map]
  rw [derivedSeries_succ, Subgroup.map_commutator, h1]

/-- The subgroup generated by pairwise commuting elements is commutative. -/
theorem closure_le_centralizer_closure {S : Set G} (h : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x) :
    Subgroup.closure S ≤ Subgroup.centralizer (Subgroup.closure S) := by
  have h1 : Subgroup.closure S ≤ Subgroup.centralizer S :=
    (Subgroup.closure_le _).mpr fun x hx y hy => h y hy x hx
  refine (Subgroup.closure_le _).mpr fun x hx y hy => (h1 hy x hx).symm

/-- A subgroup whose commutators pairwise commute has `[[H, H], [H, H]] = 1`. -/
theorem commutator_commutator_eq_bot (H : Subgroup G)
    (h : ∀ a ∈ H, ∀ b ∈ H, ∀ c ∈ H, ∀ d ∈ H, ⁅⁅a, b⁆, ⁅c, d⁆⁆ = 1) :
    ⁅⁅H, H⁆, ⁅H, H⁆⁆ = ⊥ := by
  rw [Subgroup.commutator_eq_bot_iff_le_centralizer, Subgroup.commutator_def]
  refine closure_le_centralizer_closure ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩ _ ⟨c, hc, d, hd, rfl⟩
  exact commutatorElement_eq_one_iff_mul_comm.mp (h a ha b hb c hc d hd)

/-- **Words in the second derived subgroup vanish off generating tuples of `A₅`**: if the
coordinates of `u : Fin k → A₅` do not generate `A₅`, every `w` in the second derived subgroup
of `FreeGroup (Fin k)` evaluates to `1` at `u`. -/
theorem lift_eq_one_of_mem_derivedSeries {k : ℕ} (u : Fin k → A₅)
    (hu : Subgroup.closure (Set.range u) ≠ ⊤) {w : FreeGroup (Fin k)}
    (hw : w ∈ derivedSeries (FreeGroup (Fin k)) 2) : FreeGroup.lift u w = 1 := by
  have hR := FreeGroup.range_lift_eq_closure (f := u)
  have hmeta : ∀ a ∈ (FreeGroup.lift u).range, ∀ b ∈ (FreeGroup.lift u).range,
      ∀ c ∈ (FreeGroup.lift u).range, ∀ d ∈ (FreeGroup.lift u).range,
        ⁅⁅a, b⁆, ⁅c, d⁆⁆ = 1 := by
    intro a ha b hb c hc d hd
    by_contra hne
    refine hu ?_
    rw [← hR, eq_top_iff, ← closure_eq_top_of_commutator_ne_one hne, Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hm := Subgroup.mem_map_of_mem (FreeGroup.lift u) hw
  rw [map_derivedSeries_two, commutator_commutator_eq_bot _ hmeta] at hm
  exact Subgroup.mem_bot.mp hm

end Derived

/-! ## The generating pairs of `A₅` -/

section GeneratingPairs

/-- Every index below `60` is the index of an element of `A₅`. -/
theorem exists_idx_eq {i : ℕ} (hi : i < 60) : ∃ g : A₅, idx g = i := by
  have himg : Finset.univ.image idx = Finset.range 60 := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (idx_lt g)
    · rw [Finset.card_image_of_injective _ idx_injective, Finset.card_range, Finset.card_univ,
        ← Nat.card_eq_fintype_card, natCard_A₅]
  obtain ⟨g, -, hg⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_range.mpr hi)
  exact ⟨g, hg⟩

/-- Each list of `maxD` contains `59`, misses an index below `60`, and is closed under the
products and inverses of the table. -/
theorem maxD_closed_check : maxD.all (fun p => p.1.contains 59 &&
    (List.range 60).any (fun i => !p.1.contains i) &&
      p.1.all fun x => p.1.contains (invI x) && p.1.all fun y => p.1.contains (mulI x y)) =
    true := by
  decide +kernel

/-- A set whose indices lie in a list of `maxD` does not generate `A₅`. -/
theorem closure_ne_top_of_max {p : List ℕ × List ℕ} (hp : p ∈ maxD) {S : Set A₅}
    (hS : ∀ g ∈ S, idx g ∈ p.1) : Subgroup.closure S ≠ ⊤ := by
  have h := List.all_eq_true.mp maxD_closed_check p hp
  simp only [Bool.and_eq_true, List.contains_iff_mem, List.any_eq_true, List.mem_range,
    Bool.not_eq_eq_eq_not, Bool.not_true, List.all_eq_true] at h
  obtain ⟨⟨h1, i, hi, hni⟩, hc⟩ := h
  have hni' : i ∉ p.1 := fun hm => by rw [List.contains_iff_mem.mpr hm] at hni; cases hni
  have hcl : ∀ g ∈ Subgroup.closure S, idx g ∈ p.1 := fun g hg => by
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact hS x hx
    | one => rwa [idx_one]
    | mul x y _ _ hx hy => rw [idx_mul]; exact (hc _ hx).2 _ hy
    | inv x _ hx => rw [idx_inv]; exact (hc _ hx).1
  intro htop
  obtain ⟨g, rfl⟩ := exists_idx_eq hi
  exact hni' (hcl g (htop ▸ Subgroup.mem_top g))

/-- **The generating pairs**: `a, b` generate `A₅` iff their words pass `goodGen`. -/
theorem closure_pair_eq_top_iff (a b : A₅) :
    Subgroup.closure {a, b} = ⊤ ↔ goodGen (idx a) (idx b) = true := by
  have ha : a ∈ Subgroup.closure {a, b} := Subgroup.subset_closure (by simp)
  have hb : b ∈ Subgroup.closure {a, b} := Subgroup.subset_closure (by simp)
  refine ⟨fun htop => ?_, eq_top_of_goodGen ha hb⟩
  rcases pair_cases a b with e | g | ⟨p, hp, hpa, hpb, -⟩
  · have hcomm := closure_le_centralizer_closure (S := {a, b}) (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro x (rfl | rfl) y (rfl | rfl) <;> first | rfl | exact e | exact e.symm)
    rw [htop] at hcomm
    set x : A₅ := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr
      (by decide)⟩
    set y : A₅ := ⟨Equiv.swap 0 1 * Equiv.swap 3 4, Equiv.Perm.mem_alternatingGroup.mpr
      (by decide)⟩
    have hne : y * x ≠ x * y := by decide
    exact absurd (hcomm (Subgroup.mem_top x) y (Subgroup.mem_top y)) hne
  · exact g
  · refine absurd htop (closure_ne_top_of_max hp fun g hg => ?_)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    exacts [hpa, hpb]

/-- The index pairs passing `goodGen`: `2280` of the `3600`. -/
theorem card_goodGen :
    ((Finset.range 60 ×ˢ Finset.range 60).filter fun q => goodGen q.1 q.2 = true).card =
      2280 := by
  have h : (∑ i ∈ Finset.range 60, ∑ j ∈ Finset.range 60,
      if goodGen i j = true then 1 else 0) = 2280 := by
    decide +kernel
  calc _ = ∑ q ∈ Finset.range 60 ×ˢ Finset.range 60,
        if goodGen q.1 q.2 = true then 1 else 0 := Finset.card_filter _ _
    _ = _ := Finset.sum_product _ _ _
    _ = 2280 := h

/-- **`A₅` has `2280` generating pairs.** -/
theorem ncard_generating_pairs :
    {p : A₅ × A₅ | Subgroup.closure {p.1, p.2} = ⊤}.ncard = 2280 := by
  have hinj : Function.Injective fun p : A₅ × A₅ => (idx p.1, idx p.2) := fun p q h =>
    Prod.ext (idx_injective (congrArg Prod.fst h)) (idx_injective (congrArg Prod.snd h))
  have hS : (fun p : A₅ × A₅ => (idx p.1, idx p.2)) ''
      {p : A₅ × A₅ | Subgroup.closure {p.1, p.2} = ⊤} =
      ↑((Finset.range 60 ×ˢ Finset.range 60).filter fun q => goodGen q.1 q.2 = true) := by
    ext ⟨i, j⟩
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_product,
      Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a, b⟩, h, rfl, rfl⟩
      exact ⟨⟨idx_lt a, idx_lt b⟩, (closure_pair_eq_top_iff a b).mp h⟩
    · rintro ⟨⟨hi, hj⟩, h⟩
      obtain ⟨a, rfl⟩ := exists_idx_eq hi
      obtain ⟨b, rfl⟩ := exists_idx_eq hj
      exact ⟨⟨a, b⟩, (closure_pair_eq_top_iff a b).mpr h, rfl, rfl⟩
  calc _ = _ := (Set.ncard_image_of_injective _ hinj).symm
    _ = _ := congrArg Set.ncard hS
    _ = _ := Set.ncard_coe_finset _
    _ = 2280 := card_goodGen

end GeneratingPairs

/-! ## `A₅` is not quasi-primal -/

section QuasiPrimal

/-- **No constant-free ternary word is the discriminator** on a group with an element `a ≠ 1`:
at `(1, 1, a)`, `(1, a, 1)` and `(1, a, a)` a word takes the values `a^γ`, `a^β` and `a^(β+γ)`,
with `β`, `γ` the exponent sums of `y`, `z`, while the discriminator takes `a`, `1` and `1`. -/
theorem not_discriminator {G : Type*} [Group G] [DecidableEq G] {a : G} (ha : a ≠ 1) :
    ¬ ∃ w : FreeGroup (Fin 3), ∀ x y z : G,
      FreeGroup.lift ![x, y, z] w = if x = y then z else x := by
  rintro ⟨w, hw⟩
  set e := zpowersHom G a
  set g₁ : FreeGroup (Fin 3) →* Multiplicative ℤ :=
    FreeGroup.lift ![1, 1, Multiplicative.ofAdd 1]
  set g₂ : FreeGroup (Fin 3) →* Multiplicative ℤ :=
    FreeGroup.lift ![1, Multiplicative.ofAdd 1, 1]
  have f₁ : FreeGroup.lift ![1, 1, a] = e.comp g₁ :=
    FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp [e, g₁]
  have f₂ : FreeGroup.lift ![1, a, 1] = e.comp g₂ :=
    FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp [e, g₂]
  have f₃ : FreeGroup.lift ![1, a, a] = e.comp (g₂ * g₁) :=
    FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp [e, g₁, g₂]
  have h1 := hw 1 1 a
  have h2 := hw 1 a 1
  have h3 := hw 1 a a
  have ha' : (1 : G) ≠ a := Ne.symm ha
  rw [ite_eq_left rfl] at h1
  rw [ite_eq_right ha'] at h2 h3
  rw [f₁, MonoidHom.comp_apply] at h1
  rw [f₂, MonoidHom.comp_apply] at h2
  rw [f₃, MonoidHom.comp_apply, MonoidHom.mul_apply, map_mul, h1, h2, one_mul] at h3
  exact ha h3

/-- **`A₅` is not quasi-primal**: no constant-free ternary word is the discriminator on `A₅`. -/
theorem not_discriminator_A₅ : ¬ ∃ w : FreeGroup (Fin 3), ∀ x y z : A₅,
    FreeGroup.lift ![x, y, z] w = if x = y then z else x :=
  not_discriminator (a := ⟨Equiv.swap 0 1 * Equiv.swap 2 3,
    Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩) (by decide)

end QuasiPrimal

end Compilation
