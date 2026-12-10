import WalkInvariant
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # The instance curriculum `C_b` of a group system: exact traces and local integrality

Formalises §1 of `last-gate/LINEAR-INVARIANTS.md` (the instance curriculum `C_b`, Lemma 1 and
Corollary 1) and Lemmas 4–5 and Steps 5–6 of its §4 (Step 6 from property (R) of Step 2), and plugs
Step 5 into the frozen walk of `WalkInvariant.lean` (namespace `WalkInvariant`), on the model of
`ArrowInvariant.lean`: ports form a finite type, a curriculum is a list of lessons, and an invariant
(`Invariant c I`) contains the empty state, excludes the full state and is closed under lived
steps.

Setting. `G` is a finite group, the host has `m` constraints over `n` variables with scopes
`W : Fin m → Fin 3 → Fin n`, and `b : Fin m → G` is a right-hand side: constraint `j` reads
`x (W j 0) * x (W j 1) * x (W j 2) = b j` (`Sat`). The ports (`Port m G`) are `c_j`
(`Port.con j`), `σ_j` (`Port.sel j`) and the cells `e_{W(j,r),j,h}` (`Port.cell j r h`: position
`r` of constraint `j`, value `h`). The block of `j` holds `c_j`, `σ_j` and the cells of `j`; it has
`2 + 3|G|` ports (`card_block`), and `blocks T` is the union of the blocks of `T`. A lesson is named
by a label (`Label`, its ports `ports W ℓ`): `Var(v, g)` holds the cells of `v` with value `≠ g`,
and `Con(j, a)` holds `c_j`, `σ_j` and the cells `e_{W(j,r),j,a_r}`. The curriculum `C_b`
(`curriculum W b`) lists the lessons `Var(v, g)` and `Con(j, a)` with `a ∈ R_{b_j}`
(`triples (b j)`). `𝓛_T` (`Label.InLT`) is the set of lessons `Var(v, ·)` with `v ∈ vars(T)` and
`Con(j, ·)` with `j ∈ T`. For an assignment `x`, `P_T` (`packLabels`, as a list `packList`) is
`{Var(v, x_v) : v ∈ vars(T)} ∪ {Con(j, x|_j) : j ∈ T}`, with union `a_T` (`packUnion`).

Encoding. Cells are indexed by the position `r` in the scope rather than by the variable; with
injective scopes the two indexings agree (`cell_injective`). No other result assumes injective
scopes. Only the bijective form of Corollary 1 uses that every variable lies in a constraint and
that `|G| ≥ 2`, and only `disjoint_blocks_iff` uses `|G| ≥ 2` besides.

Main results
1. Lemma 1 (exact traces). (a) `satisfiableOn_of_traceCover` : if `blocks T` is a disjoint union
   of traces `L ∩ blocks T` of lessons of `C_b` (`TraceCover`), then `T` is satisfiable
   (`exists_sat_of_traceCover` also returns the `Con` lessons used). (b) For `x` satisfying `T`,
   `exactCover_packList` : `P_T` is an exact cover of `a_T` by lessons of `C_b`, so
   `packUnion_mem_arrowA` : `a_T` is a packing union, and `blocks_subset_packUnion` :
   `blocks T ⊆ a_T`. `satisfiableOn_iff_traceCover` : `T` is satisfiable iff `blocks T` is a
   disjoint union of traces. `disjoint_blocks_iff` : for `|G| ≥ 2`, the lessons that meet
   `blocks T` are exactly those of `𝓛_T`.
2. Corollary 1. `satisfiable_iff_exists_exactCover` : `C_b` has an exact cover of all ports iff `b`
   is satisfiable; `exists_invariant_iff_not_satisfiable` : `C_b` has an invariant iff `b` is
   unsatisfiable. `exactCover_iff_packLabels`, `packLabels_image_injective` : if every variable
   lies in a constraint and `|G| ≥ 2`, the exact covers of all ports are the packings `P_[m]` of
   the solutions, listed without repetition, and distinct solutions give distinct packings.
3. Lemma 4 (marginals: the surjectivity criterion). `NoHom G K` : every homomorphism from `G` to
   the additive group of `K` is trivial. `exists_marginal_iff` : over a field `K`, the marginal map
   `M_β` (`marginalMap`) reaches every triple of functions `G → K` with equal totals, for every `β`,
   iff `NoHom G K`; the Pexider step is `pexider`. `noHom_of_perfect`, `noHom_of_coprime` : the
   hypothesis holds for perfect groups (`A₅` is one; not proved here) over every `K`, and for
   groups of order prime to `p` over `ZMod p` (for example `ℤ₃` over `ZMod 2`). The rank formula
   of Lemma 4 and the description of its image by `χ`-conditions are not formalised.
4. Lemma 5 (local integrality). `local_integrality` : if `NoHom G K` and `x` satisfies `T`, the
   cover equations of all ports have a solution over `K`, indexed by labels, that is the indicator
   of `P_T` on `𝓛_T`. `coverEq_univ`, `not_invariant_subInv` : already for `T = ∅`, the cover
   equations of `C_b` are solvable, so `C_b` has no subspace invariant (rung S1).
5. Step 5 (phase condition). `PhaseEq K c Z a` : over `K`, the indicator of `univ \ a` is a
   combination of indicators of lessons of `c` disjoint from `Z` (the identity (Φ)).
   `phaseEq_packUnion` : with `NoHom G K` and `x` satisfying `T`, `PhaseEq K C_b (blocks T) a_T`.
   `not_invariant_preimage_frozen_phase_zmod` : the frozen walk of `WalkInvariant.lean` with
   `PhaseEq` in place of the cover equations of `univ \ a`.
   `not_invariant_preimage_of_realisableFrozen` : over `ZMod p` with `NoHom G (ZMod p)`, for `x`
   satisfying `T`, frozen ports `Z ⊆ blocks T` and realisable frozen steps from `a_T`
   (`RealisableFrozen`), no pullback `feat u ⁻¹' S` is an invariant of `C_b`, whatever `S`.
6. Step 6 from property (R). `SumsCover c u Z` : property (R) of Step 2, `Sums(out \ L) ⊇ U_out`
   for every lesson `L` disjoint from `Z` (`out = univ \ Z`, `U(X) = spanFeat u X`).
   `realisableFrozen_of_sumsCover` : (R) and `Z ⊆ a` make every frozen step from `a` realisable.
   `not_invariant_preimage_of_sumsCover` : for `C_b` over `ZMod p` with `NoHom G (ZMod p)`, if `Z`
   satisfies (R) and the constraints `T₀(Z)` (`touched Z`) whose blocks meet `Z` are satisfiable,
   no pullback `feat u ⁻¹' S` is an invariant; `not_invariant_preimage_of_width` : the same when
   every set of at most `s` constraints is satisfiable and `|T₀(Z)| ≤ s`.
7. The cover-equation form of (Φ) fails. `not_coverEq_compl_packUnion` : if a constraint outside
   `T` has its whole scope in `vars T` and `x` violates it, the cover equations of `univ \ a_T`
   (lessons inside `univ \ a_T` only) are unsolvable over every field; and
   `exists_not_coverEq_compl_packUnion` : this happens for every nontrivial `G`, with injective
   scopes (two constraints on one scope). So Step 5 does not give the hypothesis
   `CoverEq (ZMod p) c (univ \ a)` of `WalkInvariant.not_invariant_preimage_frozen_zmod`: the
   lessons of (Φ) avoid `blocks T` but may meet `a_T` outside `blocks T`. It gives the weaker
   `PhaseEq` (`phaseEq_of_coverEq`), which is all that Step 6 uses.

Reading: Steps 3 to 6 of the S2 proof hold in Lean for `C_b`. What Theorems 1–2 still need is a
set `Z` of frozen ports with property (R) and a bound on `|T₀(Z)|` by the satisfiability width:
the closure (Step 1: greedy over `F₂`, Edmonds or Fourier closure over `F_p`) with its round count
(`|T₀| ≤ Δr`, `kr` or `r(D′ + M − 1)`), and the realisability (Step 2: equal ranks over `F₂`, ALM
or the counting lemma over `F_p`).
-/

namespace GadgetCurriculum

open Finset M2 ArrowInvariant LinearInvariant WalkInvariant

/-! ## Ports and labels -/

/-- The ports of the gadget of `m` constraints over the group `G`. The cell `cell j r h` stands
for the port `e_{W(j,r),j,h}` of the paper. -/
inductive Port (m : ℕ) (G : Type*)
  /-- The port `c_j` of constraint `j`. -/
  | con (j : Fin m)
  /-- The selector `σ_j` of constraint `j`. -/
  | sel (j : Fin m)
  /-- The cell of value `h` at position `r` of constraint `j`. -/
  | cell (j : Fin m) (r : Fin 3) (h : G)
  deriving DecidableEq, Fintype

/-- The constraint whose block contains the port. -/
def Port.constraint {m : ℕ} {G : Type*} : Port m G → Fin m
  | .con j => j
  | .sel j => j
  | .cell j _ _ => j

/-- The names of the lessons: `Var(v, g)` for a variable `v` and a value `g`, and `Con(j, a)` for a
constraint `j` and a triple `a`. -/
inductive Label (n m : ℕ) (G : Type*)
  /-- The lesson `Var(v, g)`. -/
  | var (v : Fin n) (g : G)
  /-- The lesson `Con(j, a)`. -/
  | con (j : Fin m) (a : Fin 3 → G)
  deriving DecidableEq, Fintype

/-! ## Marginals (Lemma 4) -/

section Marginals

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The solution set `R_β = {a ∈ G³ : a₁a₂a₃ = β}` of one constraint. -/
def triples (β : G) : Finset (Fin 3 → G) := univ.filter fun a => a 0 * a 1 * a 2 = β

/-- Membership in `R_β`. -/
theorem mem_triples {β : G} {a : Fin 3 → G} : a ∈ triples β ↔ a 0 * a 1 * a 2 = β := by
  simp [triples]

/-- `Hom(G, K) = 0`: every homomorphism from `G` to the additive group of `K` is trivial. -/
def NoHom (G K : Type*) [Group G] [AddGroup K] : Prop := ∀ χ : G →* Multiplicative K, χ = 1

variable {K : Type*} [Field K]

omit [Fintype G] [DecidableEq G] in
/-- A perfect group (commutator subgroup `⊤`, for example `A₅`) has no nontrivial homomorphism to
an abelian group. -/
theorem noHom_of_perfect {K : Type*} [AddCommGroup K] (h : commutator G = ⊤) : NoHom G K := by
  intro χ
  ext g
  have hk := Abelianization.commutator_subset_ker χ
  rw [h] at hk
  exact hk (Subgroup.mem_top g)

omit [DecidableEq G] in
/-- A group of order prime to `p` has no nontrivial homomorphism to `ZMod p`: `|G| • χ g = 0` and
`|G|` is a unit. -/
theorem noHom_of_coprime {p : ℕ} (h : (Fintype.card G).Coprime p) : NoHom G (ZMod p) := by
  intro χ
  ext g
  have h1 : Multiplicative.toAdd (χ g ^ Fintype.card G) = 0 := by
    rw [← map_pow, pow_card_eq_one, map_one, toAdd_one]
  rw [toAdd_pow, nsmul_eq_mul] at h1
  have hu := (ZMod.isUnit_iff_coprime _ _).2 h
  simpa using (hu.mul_right_eq_zero).1 h1

omit [Fintype G] [DecidableEq G] in
/-- Under `NoHom G K`, every map `χ : G → K` with `χ (x * y) = χ x + χ y` vanishes. -/
theorem NoHom.eq_zero (hG : NoHom G K) {χ : G → K} (hχ : ∀ x y, χ (x * y) = χ x + χ y)
    (g : G) : χ g = 0 := by
  have h := congrArg (fun f : G →* Multiplicative K => Multiplicative.toAdd (f g))
    (hG (MonoidHom.mk' (fun g => Multiplicative.ofAdd (χ g)) (fun x y => by rw [hχ]; rfl)))
  simpa using h

/-- **Pexider step of Lemma 4.** Under `NoHom G K`, if `φ₀(a₀) + φ₁(a₁) + φ₂(a₂) = 0` for every
`a ∈ R_β`, then each `φ_r` is a constant `c_r`, and `c₀ + c₁ + c₂ = 0`. (With `ψ(z) = φ₂(z⁻¹β)`,
the map `z ↦ ψ(1) − ψ(z)` is a homomorphism.) -/
theorem pexider (hG : NoHom G K) {β : G} {φ : Fin 3 → G → K}
    (h : ∀ a ∈ triples β, φ 0 (a 0) + φ 1 (a 1) + φ 2 (a 2) = 0) :
    ∃ c : Fin 3 → K, (∀ r g, φ r g = c r) ∧ c 0 + c 1 + c 2 = 0 := by
  have E : ∀ x y : G, φ 0 x + φ 1 y + φ 2 ((x * y)⁻¹ * β) = 0 := fun x y =>
    h ![x, y, (x * y)⁻¹ * β] (by simp [mem_triples, mul_assoc])
  have E1 : ∀ x : G, φ 0 x + φ 1 1 + φ 2 (x⁻¹ * β) = 0 := fun x => by simpa using E x 1
  have E2 : ∀ y : G, φ 0 1 + φ 1 y + φ 2 (y⁻¹ * β) = 0 := fun y => by simpa using E 1 y
  have E3 : φ 0 1 + φ 1 1 + φ 2 β = 0 := by simpa using E 1 1
  have hχ : ∀ x y : G, φ 2 β - φ 2 ((x * y)⁻¹ * β) =
      (φ 2 β - φ 2 (x⁻¹ * β)) + (φ 2 β - φ 2 (y⁻¹ * β)) := fun x y => by
    linear_combination -(E x y) + E1 x + E2 y - E3
  have hψ : ∀ z : G, φ 2 (z⁻¹ * β) = φ 2 β := fun z => by
    have := hG.eq_zero (χ := fun z => φ 2 β - φ 2 (z⁻¹ * β)) hχ z
    linear_combination -this
  refine ⟨![φ 0 1, φ 1 1, φ 2 β], fun r g => ?_, by simpa using E3⟩
  fin_cases r
  · show φ 0 g = φ 0 1
    linear_combination E1 g - E3 - hψ g
  · show φ 1 g = φ 1 1
    linear_combination E2 g - E3 - hψ g
  · show φ 2 g = φ 2 β
    have := hψ (β * g⁻¹)
    rwa [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one] at this

/-- The marginal map `M_β : K^{R_β} → (K^G)³`, `m_r(h) = ∑_{a ∈ R_β, a_r = h} z(a)`, on weightings
of all of `G³` (only the values on `R_β` count), with the target indexed by `Fin 3 × G`. -/
def marginalMap (β : G) : ((Fin 3 → G) → K) →ₗ[K] (Fin 3 × G → K) where
  toFun z rh := ∑ a ∈ triples β with a rh.1 = rh.2, z a
  map_add' z z' := by
    funext rh
    simp [Finset.sum_add_distrib]
  map_smul' c z := by
    funext rh
    simp [Finset.mul_sum]

/-- Value of the marginal map. -/
theorem marginalMap_apply (β : G) (z : (Fin 3 → G) → K) (r : Fin 3) (h : G) :
    marginalMap β z (r, h) = ∑ a ∈ triples β with a r = h, z a := rfl

/-- **Lemma 4, surjectivity.** Under `NoHom G K`, every triple `t` of functions `G → K` with equal
totals is the marginal triple of some weighting of `R_β`. A linear form vanishing on the image of
`M_β` is given by `φ₀, φ₁, φ₂` with `φ₀(a₀) + φ₁(a₁) + φ₂(a₂) = 0` on `R_β`; by `pexider` they are
constants with sum zero, so the form vanishes on `t`. -/
theorem exists_marginal (hG : NoHom G K) (β : G) (t : Fin 3 × G → K)
    (ht : ∀ r, ∑ h, t (r, h) = ∑ h, t (0, h)) :
    ∃ z : (Fin 3 → G) → K, ∀ r h, ∑ a ∈ triples β with a r = h, z a = t (r, h) := by
  by_contra hne
  have ht' : t ∉ LinearMap.range (marginalMap (K := K) β) := by
    rintro ⟨z, hz⟩
    exact hne ⟨z, fun r h => congrFun hz (r, h)⟩
  obtain ⟨φ, hφt, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ht' inferInstance
  have hφeq : ∀ v : Fin 3 × G → K, φ v = ∑ q, v q * φ (fun q' => if q = q' then 1 else 0) := by
    intro v
    rw [LinearMap.pi_apply_eq_sum_univ φ v]
    simp only [smul_eq_mul]
  have hzero : ∀ a ∈ triples β, φ (fun q' => if ((0 : Fin 3), a 0) = q' then 1 else 0) +
      φ (fun q' => if ((1 : Fin 3), a 1) = q' then 1 else 0) +
      φ (fun q' => if ((2 : Fin 3), a 2) = q' then 1 else 0) = 0 := by
    intro a ha
    have hmem : marginalMap β (fun a' => if a' = a then (1 : K) else 0) ∈
        LinearMap.range (marginalMap (K := K) β) := ⟨_, rfl⟩
    have h0 : φ (marginalMap β (fun a' => if a' = a then (1 : K) else 0)) = 0 := by
      have := Submodule.mem_map_of_mem (f := φ) hmem
      rwa [hφ, Submodule.mem_bot] at this
    have hM : marginalMap β (fun a' => if a' = a then (1 : K) else 0) =
        fun q => if a q.1 = q.2 then 1 else 0 := by
      funext q
      rw [marginalMap_apply, Finset.sum_ite_eq']
      simp [ha]
    rw [hM, hφeq, Fintype.sum_prod_type] at h0
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Fin.sum_univ_three] at h0
    exact h0
  obtain ⟨c, hc, hsum⟩ := pexider hG (φ := fun r h => φ (fun q' => if (r, h) = q' then 1 else 0))
    hzero
  apply hφt
  rw [hφeq, Fintype.sum_prod_type]
  simp only [hc, ← Finset.sum_mul]
  rw [Fin.sum_univ_three, ht 1, ht 2]
  linear_combination (∑ h, t (0, h)) * hsum

/-- **Lemma 4, converse.** If the marginal maps reach every triple with equal totals, then
`NoHom G K`: for a homomorphism `χ`, the triple `(δ_g, δ_1, δ_1)` is a marginal triple on `R_1`
only if `χ g = χ 1 = 0`. -/
theorem noHom_of_exists_marginal
    (h : ∀ (β : G) (t : Fin 3 × G → K), (∀ r, ∑ h, t (r, h) = ∑ h, t (0, h)) →
      ∃ z : (Fin 3 → G) → K, ∀ r h, ∑ a ∈ triples β with a r = h, z a = t (r, h)) :
    NoHom G K := by
  intro χ
  ext g
  set f : G → K := fun g => Multiplicative.toAdd (χ g) with hf
  have hadd : ∀ x y, f (x * y) = f x + f y := fun x y => by simp [hf]
  have h1 : f 1 = 0 := by simp [hf]
  let t : Fin 3 × G → K := fun q => if q.2 = (if q.1 = 0 then g else 1) then 1 else 0
  obtain ⟨z, hz⟩ := h 1 t (fun r => by by_cases hr : r = 0 <;> simp [t, hr])
  have key : ∀ a ∈ triples (1 : G), f (a 0) + f (a 1) + f (a 2) = 0 := fun a ha => by
    rw [← hadd, ← hadd, mem_triples.1 ha, h1]
  have hS : ∑ a ∈ triples (1 : G), z a * (f (a 0) + f (a 1) + f (a 2)) = 0 :=
    Finset.sum_eq_zero fun a ha => by rw [key a ha, mul_zero]
  have hfib : ∀ r : Fin 3, ∑ a ∈ triples (1 : G), z a * f (a r) = ∑ h, f h * t (r, h) := by
    intro r
    rw [← Finset.sum_fiberwise (triples (1 : G)) (fun a => a r)]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← hz r h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.1 ha).2, mul_comm]
  simp only [mul_add, Finset.sum_add_distrib, hfib] at hS
  simp only [t, Fin.isValue, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, (by decide : (1 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 0), ite_false,
    h1, add_zero] at hS
  simpa [hf] using hS

/-- **Lemma 4, surjectivity criterion.** The marginal maps `M_β` reach every triple with equal
totals, for every `β`, iff `Hom(G, K) = 0`. -/
theorem exists_marginal_iff :
    NoHom G K ↔ ∀ (β : G) (t : Fin 3 × G → K), (∀ r, ∑ h, t (r, h) = ∑ h, t (0, h)) →
      ∃ z : (Fin 3 → G) → K, ∀ r h, ∑ a ∈ triples β with a r = h, z a = t (r, h) :=
  ⟨fun hG => exists_marginal hG, noHom_of_exists_marginal⟩

end Marginals

/-! ## Weights of labels pushed to lessons -/

section Push

variable {α ι K : Type*} [DecidableEq α] [AddCommMonoid K]

/-- The weight of a lesson `L`: the total weight of the labels of `s` that name `L`. Several labels
may name the same set of ports (for example, every `Var(v, g)` is empty when `|G| = 1`). -/
def pushWeight (s : Finset ι) (f : ι → Finset α) (y : ι → K) (L : Finset α) : K :=
  ∑ ℓ ∈ s with f ℓ = L, y ℓ

/-- Summing pushed weights over the lessons with a property sums the label weights over the labels
whose lesson has it. -/
theorem sum_pushWeight (s : Finset ι) (f : ι → Finset α) (y : ι → K) (P : Finset α → Prop)
    [DecidablePred P] :
    ∑ L ∈ s.image f with P L, pushWeight s f y L = ∑ ℓ ∈ s with P (f ℓ), y ℓ := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := s.filter fun ℓ => P (f ℓ))
    (t := (s.image f).filter P) (g := f) (fun ℓ hℓ => ?_) y]
  · refine Finset.sum_congr rfl fun L hL => ?_
    unfold pushWeight
    rw [Finset.filter_filter]
    refine Finset.sum_congr (Finset.filter_congr fun ℓ _ => ?_) fun _ _ => rfl
    constructor
    · intro h
      exact ⟨h ▸ (Finset.mem_filter.1 hL).2, h⟩
    · exact fun h => h.2
  · obtain ⟨hs, hP⟩ := Finset.mem_filter.1 hℓ
    exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem f hs, hP⟩

end Push

/-! ## The phase condition and the frozen walk -/

section Phase

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- **Phase condition** (the identity (Φ) of Step 5, coefficient form): some weighting `y` of the
lessons of `c` disjoint from `Z` covers every port outside `a` once and every port of `a` zero
times, `∑_{L ∈ c, L ∩ Z = ∅, q ∈ L} y L = [q ∉ a]`. Unlike `CoverEq K c (univ \ a)`, the lessons
need not lie inside `univ \ a`: their coefficients may cancel on `a`. -/
def PhaseEq (K : Type*) [Field K] (c : List (Finset α)) (Z a : Finset α) : Prop :=
  ∃ y : Finset α → K, ∀ q, ∑ L ∈ c.toFinset with (Disjoint L Z ∧ q ∈ L), y L =
    if q ∈ a then 0 else 1

variable {K : Type*} [Field K]

/-- The phase condition writes the indicator of `univ \ a` as a combination of indicators of
lessons disjoint from `Z`. -/
theorem ind_compl_eq_sum_of_phaseEq {c : List (Finset α)} {Z a : Finset α} {y : Finset α → K}
    (hy : ∀ q, ∑ L ∈ c.toFinset with (Disjoint L Z ∧ q ∈ L), y L = if q ∈ a then 0 else 1) :
    ind K (univ \ a) = ∑ L ∈ c.toFinset with Disjoint L Z, y L • ind K L := by
  funext q
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, ind_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, Finset.filter_filter, hy q]
  by_cases hq : q ∈ a <;> simp [hq]

/-- The phase condition is weaker than the cover equations of `univ \ a` when `Z ⊆ a`: a lesson
inside `univ \ a` avoids `Z`. -/
theorem phaseEq_of_coverEq {c : List (Finset α)} {Z a : Finset α} (hZa : Z ⊆ a)
    (h : CoverEq K c (univ \ a)) : PhaseEq K c Z a := by
  obtain ⟨y, hy⟩ := h
  refine ⟨fun L => if L ⊆ univ \ a then y L else 0, fun q => ?_⟩
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_filter]
  by_cases hq : q ∈ a
  · rw [ite_eq_left hq]
    refine Finset.sum_eq_zero fun L hL => absurd hq ?_
    obtain ⟨-, ⟨-, hqL⟩, hLa⟩ := Finset.mem_filter.1 hL
    exact (Finset.mem_sdiff.1 (hLa hqL)).2
  · rw [ite_eq_right hq, ← hy q (Finset.mem_sdiff.2 ⟨Finset.mem_univ q, hq⟩)]
    refine Finset.sum_congr (Finset.filter_congr fun L _ => ?_) fun _ _ => rfl
    constructor
    · rintro ⟨⟨-, hqL⟩, hLa⟩
      exact ⟨hLa, hqL⟩
    · rintro ⟨hLa, hqL⟩
      exact ⟨⟨Finset.disjoint_of_subset_right hZa
        (Finset.disjoint_of_subset_left hLa Finset.sdiff_disjoint), hqL⟩, hLa⟩

omit [Fintype α] in
/-- The phase condition passes to smaller frozen sets. -/
theorem PhaseEq.mono {c : List (Finset α)} {Z Z' a : Finset α} (hZ : Z' ⊆ Z)
    (h : PhaseEq K c Z a) : PhaseEq K c Z' a := by
  obtain ⟨y, hy⟩ := h
  refine ⟨fun L => if Disjoint L Z then y L else 0, fun q => ?_⟩
  rw [← hy q, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_filter]
  refine Finset.sum_congr (Finset.filter_congr fun L _ => ?_) fun _ _ => rfl
  constructor
  · rintro ⟨⟨-, hqL⟩, hLZ⟩
    exact ⟨hLZ, hqL⟩
  · rintro ⟨hLZ, hqL⟩
    exact ⟨⟨Finset.disjoint_of_subset_right hZ hLZ, hqL⟩, hLZ⟩

section Sums

variable {p : ℕ} {M : Type*} [AddCommMonoid M] [Module (ZMod p) M]

/-- `U(X)`: the span of the features `u_q = feat u {q}` of the ports `q ∈ X`. -/
def spanFeat (u : (α → ZMod p) →ₗ[ZMod p] M) (X : Finset α) : Submodule (ZMod p) M :=
  Submodule.span (ZMod p) ((fun q => feat u {q}) '' (X : Set α))

omit [Fintype α] in
/-- The feature of a state is the sum of the features of its ports. -/
theorem feat_eq_sum (u : (α → ZMod p) →ₗ[ZMod p] M) (w : Finset α) :
    feat u w = ∑ q ∈ w, feat u {q} := by
  have h : ind (ZMod p) w = ∑ q ∈ w, ind (ZMod p) {q} := by
    funext x
    rw [Finset.sum_apply]
    simp only [ind_apply, Finset.mem_singleton]
    rw [Finset.sum_ite_eq]
  simp only [feat]
  rw [h, map_sum]

omit [Fintype α] in
/-- The feature of a state inside `X` lies in `U(X)`. -/
theorem feat_mem_spanFeat (u : (α → ZMod p) →ₗ[ZMod p] M) {X w : Finset α} (h : w ⊆ X) :
    feat u w ∈ spanFeat u X := by
  rw [feat_eq_sum]
  exact Submodule.sum_mem _ fun q hq => Submodule.subset_span ⟨q, h hq, rfl⟩

/-- **Property (R) of Step 2**: for every lesson `L` disjoint from the frozen ports `Z`, every
element of `U_out = U(univ \ Z)` is the feature of a state inside `(univ \ Z) \ L`
(`Sums(out \ L) ⊇ U_out`). -/
def SumsCover (c : List (Finset α)) (u : (α → ZMod p) →ₗ[ZMod p] M) (Z : Finset α) : Prop :=
  ∀ L ∈ c, Disjoint L Z → ∀ t ∈ spanFeat u (univ \ Z), ∃ w ⊆ (univ \ Z) \ L, feat u w = t

/-- **(R) makes every frozen step realisable** (the step check of Step 6). From `a ⊇ Z`, every
feature reached by the frozen walk is `feat u Z + t` with `t ∈ U_out`, since `a \ Z` and every
lesson disjoint from a state containing `Z` lie in `univ \ Z`; (R) gives `w ⊆ (univ \ Z) \ L`
of feature `t`, and `Z ∪ w` is the required state. -/
theorem realisableFrozen_of_sumsCover {c : List (Finset α)} {u : (α → ZMod p) →ₗ[ZMod p] M}
    {Z a : Finset α} (hZa : Z ⊆ a) (hR : SumsCover c u Z) : RealisableFrozen c (feat u) Z a := by
  have key : ∀ s ∈ ReachFrozen c (feat u) Z a, ∃ t ∈ spanFeat u (univ \ Z), s = feat u Z + t := by
    intro s hs
    induction hs with
    | base =>
      refine ⟨feat u (a \ Z), feat_mem_spanFeat u
        (Finset.sdiff_subset_sdiff (Finset.subset_univ a) le_rfl), ?_⟩
      rw [← feat_union u Finset.sdiff_disjoint, Finset.union_sdiff_of_subset hZa]
    | @step w L _ hZw hL hd ih =>
      obtain ⟨t, ht, hwt⟩ := ih
      refine ⟨t + feat u L, add_mem ht (feat_mem_spanFeat u fun q hq => ?_), ?_⟩
      · exact Finset.mem_sdiff.2 ⟨Finset.mem_univ q, fun hqZ =>
          Finset.disjoint_left.1 hd hq (hZw hqZ)⟩
      · rw [feat_union u hd, hwt, add_assoc]
  intro s hs L hL hLZ
  obtain ⟨t, ht, rfl⟩ := key s hs
  obtain ⟨w, hw, hfw⟩ := hR L hL hLZ t ht
  have hwZ : Disjoint w Z := Finset.disjoint_of_subset_left (hw.trans Finset.sdiff_subset)
    Finset.sdiff_disjoint
  have hwL : Disjoint L w := Finset.disjoint_of_subset_right hw Finset.disjoint_sdiff
  refine ⟨Z ∪ w, by rw [feat_union u hwZ, hfw], Finset.subset_union_left, ?_⟩
  exact Finset.disjoint_union_right.2 ⟨hLZ, hwL⟩

end Sums

variable {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommMonoid M] [Module (ZMod p) M]

/-- **Frozen walk with the phase condition** (Step 6 as in the paper). Over `ZMod p`, let `a` be a
packing union. If every frozen step from `a` is realisable and the phase condition holds, the walk
reaches the feature of the full state: `feat u univ = feat u a + ∑ y L • feat u L` over lessons
disjoint from `Z`. This is `WalkInvariant.univ_mem_reach_frozen_zmod` with `PhaseEq` in place of
the cover equations of `univ \ a`. -/
theorem univ_mem_reach_frozen_phase_zmod {c : List (Finset α)} (u : (α → ZMod p) →ₗ[ZMod p] M)
    {Z a : Finset α} (ha : a ∈ arrowA c) (hr : RealisableFrozen c (feat u) Z a)
    (hΦ : PhaseEq (ZMod p) c Z a) : feat u univ ∈ Reach c (feat u) := by
  refine reachFrozen_subset_reach (Z := Z) ha ?_
  rw [reachFrozen_eq_add_closure (stepAdditive_feat c u) hr]
  obtain ⟨y, hy⟩ := hΦ
  refine ⟨u (ind (ZMod p) (univ \ a)), ?_, ?_⟩
  · rw [← SetLike.mem_coe, ← span_zmod_eq_closure (n := p), SetLike.mem_coe,
      ind_compl_eq_sum_of_phaseEq hy, map_sum]
    refine Submodule.sum_mem _ fun L hL => ?_
    obtain ⟨hLc, hLZ⟩ := Finset.mem_filter.1 hL
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨L, ⟨List.mem_toFinset.1 hLc, hLZ⟩, rfl⟩)
  · show u (ind (ZMod p) univ) = u (ind (ZMod p) a) + u (ind (ZMod p) (univ \ a))
    rw [← map_add, ← ind_union_of_disjoint Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ a)]

/-- **No pullback invariant with frozen rich fibres and the phase condition.** Under the hypotheses
of `univ_mem_reach_frozen_phase_zmod`, no pullback `feat u ⁻¹' S` is an invariant, whatever the set
`S`. -/
theorem not_invariant_preimage_frozen_phase_zmod {c : List (Finset α)}
    (u : (α → ZMod p) →ₗ[ZMod p] M) {Z a : Finset α} (ha : a ∈ arrowA c)
    (hr : RealisableFrozen c (feat u) Z a) (hΦ : PhaseEq (ZMod p) c Z a) (S : Set M) :
    ¬ Invariant c (feat u ⁻¹' S) := fun hI =>
  (exists_invariant_preimage_iff c _).1 ⟨S, hI⟩ (univ_mem_reach_frozen_phase_zmod u ha hr hΦ)

/-- **No pullback invariant from (R) and the phase condition** (Step 6 from Steps 1–5): over
`ZMod p`, a packing union `a ⊇ Z`, property (R) for `Z` and the phase condition leave no pullback
invariant. -/
theorem not_invariant_preimage_of_sumsCover_zmod {c : List (Finset α)}
    (u : (α → ZMod p) →ₗ[ZMod p] M) {Z a : Finset α} (ha : a ∈ arrowA c) (hZa : Z ⊆ a)
    (hR : SumsCover c u Z) (hΦ : PhaseEq (ZMod p) c Z a) (S : Set M) :
    ¬ Invariant c (feat u ⁻¹' S) :=
  not_invariant_preimage_frozen_phase_zmod u ha (realisableFrozen_of_sumsCover hZa hR) hΦ S

end Phase

/-! ## The host: lessons, blocks and the packing of an assignment -/

section Host

variable {n m : ℕ} {G : Type*}

/-- Membership of a port in the lesson named by a label: `e_{v,j,h} ∈ Var(v, g)` iff `h ≠ g`, and
`Con(j, a)` holds `c_j`, `σ_j` and the cells `e_{W(j,r),j,a_r}`. -/
def Label.Mem (W : Fin m → Fin 3 → Fin n) : Label n m G → Port m G → Prop
  | .var v g, .cell j r h => W j r = v ∧ h ≠ g
  | .var _ _, .con _ => False
  | .var _ _, .sel _ => False
  | .con j _, .con j' => j' = j
  | .con j _, .sel j' => j' = j
  | .con j a, .cell j' r h => j' = j ∧ h = a r

/-- The label belongs to the packing of the assignment `x`: it is `Var(v, x_v)` or
`Con(j, x|_j)`. -/
def Label.Agrees (W : Fin m → Fin 3 → Fin n) (x : Fin n → G) : Label n m G → Prop
  | .var v g => g = x v
  | .con j a => a = fun r => x (W j r)

/-- `vars(T)`: the variables in the scope of some constraint of `T`. -/
def vars (W : Fin m → Fin 3 → Fin n) (T : Finset (Fin m)) : Finset (Fin n) :=
  univ.filter fun v => ∃ j ∈ T, ∃ r, W j r = v

/-- The labels of `𝓛_T`: `Var(v, ·)` with `v ∈ vars(T)` and `Con(j, ·)` with `j ∈ T`. -/
def Label.InLT (W : Fin m → Fin 3 → Fin n) (T : Finset (Fin m)) : Label n m G → Prop
  | .var v _ => v ∈ vars W T
  | .con j _ => j ∈ T

/-- Membership in `𝓛_T` is decidable. -/
instance (W : Fin m → Fin 3 → Fin n) (T : Finset (Fin m)) :
    DecidablePred (Label.InLT (G := G) W T) :=
  fun ℓ => by cases ℓ <;> simp only [Label.InLT] <;> infer_instance

/-- `blocks(T)`: the ports of the blocks of the constraints of `T`. -/
def blocks [Fintype G] (T : Finset (Fin m)) : Finset (Port m G) :=
  univ.filter fun q => q.constraint ∈ T

/-- Membership in `blocks(T)`. -/
theorem mem_blocks [Fintype G] {T : Finset (Fin m)} {q : Port m G} :
    q ∈ blocks T ↔ q.constraint ∈ T := by
  simp [blocks]

/-- Membership in `vars(T)`. -/
theorem mem_vars {W : Fin m → Fin 3 → Fin n} {T : Finset (Fin m)} {v : Fin n} :
    v ∈ vars W T ↔ ∃ j ∈ T, ∃ r, W j r = v := by
  simp [vars]

/-- With injective scopes, the cell `(j, r, h)` determines the paper's port `e_{W(j,r),j,h}` and
conversely. -/
theorem cell_injective {W : Fin m → Fin 3 → Fin n} (hW : ∀ j, Function.Injective (W j)) :
    Function.Injective fun q : Fin m × Fin 3 × G => (W q.1 q.2.1, q.1, q.2.2) := by
  rintro ⟨j, r, h⟩ ⟨j', r', h'⟩ he
  simp only [Prod.mk.injEq] at he
  obtain ⟨hv, rfl, rfl⟩ := he
  rw [hW j hv]

variable [DecidableEq G]

/-- Membership of a port in a lesson is decidable. -/
instance (W : Fin m → Fin 3 → Fin n) (ℓ : Label n m G) : DecidablePred (Label.Mem W ℓ) :=
  fun q => by cases ℓ <;> cases q <;> simp only [Label.Mem] <;> infer_instance

/-- Membership in the packing of an assignment is decidable. -/
instance (W : Fin m → Fin 3 → Fin n) (x : Fin n → G) :
    DecidablePred (Label.Agrees W x) :=
  fun ℓ => by cases ℓ <;> simp only [Label.Agrees] <;> infer_instance

variable [Fintype G]

/-- A block has `2 + 3|G|` ports. -/
theorem card_block (j : Fin m) :
    (blocks {j} : Finset (Port m G)).card = 2 + 3 * Fintype.card G := by
  have he : (blocks {j} : Finset (Port m G)) = insert (.con j) (insert (.sel j)
      ((univ : Finset (Fin 3 × G)).image fun p => Port.cell j p.1 p.2)) := by
    ext q
    cases q <;> simp [blocks, Port.constraint, eq_comm]
  rw [he, Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (fun p p' h => by
      obtain ⟨r, h⟩ := p
      obtain ⟨r', h'⟩ := p'
      simp only [Port.cell.injEq, true_and] at h
      rw [h.1, h.2]),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  ring

/-- The lesson named by a label, as a set of ports. -/
def ports (W : Fin m → Fin 3 → Fin n) (ℓ : Label n m G) : Finset (Port m G) :=
  univ.filter (Label.Mem W ℓ)

/-- The labels of the packing `P_T` of the assignment `x`: `Var(v, x_v)` for `v ∈ vars(T)` and
`Con(j, x|_j)` for `j ∈ T`. -/
def packLabels (W : Fin m → Fin 3 → Fin n) (T : Finset (Fin m)) (x : Fin n → G) :
    Finset (Label n m G) :=
  univ.filter fun ℓ => Label.InLT W T ℓ ∧ Label.Agrees W x ℓ

/-- `a_T`: the union of the lessons of the packing `P_T`. -/
def packUnion (W : Fin m → Fin 3 → Fin n) (T : Finset (Fin m)) (x : Fin n → G) :
    Finset (Port m G) :=
  (packLabels W T x).biUnion (ports W)

/-- The lessons of the packing `P_T`, as a list without repetition. -/
noncomputable def packList (W : Fin m → Fin 3 → Fin n) (T : Finset (Fin m)) (x : Fin n → G) :
    List (Finset (Port m G)) :=
  ((packLabels W T x).image (ports W)).toList

section Mem

variable {W : Fin m → Fin 3 → Fin n}

/-- Membership in a lesson. -/
@[simp] theorem mem_ports {ℓ : Label n m G} {q : Port m G} :
    q ∈ ports W ℓ ↔ Label.Mem W ℓ q := by simp [ports]

/-- Membership in the packing `P_T`. -/
theorem mem_packLabels {T : Finset (Fin m)} {x : Fin n → G} {ℓ : Label n m G} :
    ℓ ∈ packLabels W T x ↔ Label.InLT W T ℓ ∧ Label.Agrees W x ℓ := by
  simp [packLabels]

/-- Membership in `a_T`. -/
theorem mem_packUnion {T : Finset (Fin m)} {x : Fin n → G} {q : Port m G} :
    q ∈ packUnion W T x ↔ ∃ ℓ ∈ packLabels W T x, q ∈ ports W ℓ := by
  simp [packUnion]

/-- **The lessons of the packing of an assignment are pairwise disjoint** (Lemma 1(b)). Distinct
`Var` lessons hold cells of distinct variables, distinct `Con` lessons lie in distinct blocks, and
`Con(j, x|_j)` holds only the cells `e_{v,j,x_v}`, which `Var(v, x_v)` excludes. -/
theorem disjoint_ports_of_agrees {x : Fin n → G} {ℓ ℓ' : Label n m G}
    (h : Label.Agrees W x ℓ) (h' : Label.Agrees W x ℓ') (hne : ℓ ≠ ℓ') :
    Disjoint (ports W ℓ) (ports W ℓ') := by
  rw [Finset.disjoint_left]
  intro q hq hq'
  rw [mem_ports] at hq hq'
  cases ℓ with
  | var v g =>
    cases ℓ' with
    | var v' g' =>
      cases q <;> simp only [Label.Mem] at hq hq'
      simp only [Label.Agrees] at h h'
      exact hne (by rw [h, h', ← hq.1, ← hq'.1])
    | con j' a' =>
      cases q <;> simp only [Label.Mem] at hq hq'
      simp only [Label.Agrees] at h h'
      obtain ⟨hv, hg⟩ := hq
      obtain ⟨hj, ha⟩ := hq'
      subst hj
      exact hg (by rw [ha, h', h, ← hv])
  | con j a =>
    cases ℓ' with
    | var v' g' =>
      cases q <;> simp only [Label.Mem] at hq hq'
      simp only [Label.Agrees] at h h'
      obtain ⟨hv, hg⟩ := hq'
      obtain ⟨hj, ha⟩ := hq
      subst hj
      exact hg (by rw [ha, h', h, ← hv])
    | con j' a' =>
      simp only [Label.Agrees] at h h'
      have hj : j = j' := by cases q <;> simp only [Label.Mem] at hq hq' <;> simp_all
      exact hne (by rw [h, h', hj])

/-- A lesson outside `𝓛_T` avoids `blocks(T)`. -/
theorem disjoint_blocks_of_not_inLT {T : Finset (Fin m)} {ℓ : Label n m G}
    (h : ¬ Label.InLT W T ℓ) : Disjoint (ports W ℓ) (blocks T) := by
  rw [Finset.disjoint_left]
  intro q hq hqB
  rw [mem_ports] at hq
  rw [mem_blocks] at hqB
  cases ℓ with
  | var v g =>
    simp only [Label.InLT, mem_vars, not_exists, not_and] at h
    cases q <;> simp only [Label.Mem] at hq
    simp only [Port.constraint] at hqB
    exact h _ hqB _ hq.1
  | con j a =>
    simp only [Label.InLT] at h
    cases q <;> simp only [Label.Mem, Port.constraint] at hq hqB <;> simp_all

/-- For `|G| ≥ 2`, a lesson of `𝓛_T` meets `blocks(T)`. -/
theorem not_disjoint_blocks_of_inLT [Nontrivial G] {T : Finset (Fin m)} {ℓ : Label n m G}
    (h : Label.InLT W T ℓ) : ¬ Disjoint (ports W ℓ) (blocks T) := by
  rw [Finset.not_disjoint_iff]
  cases ℓ with
  | var v g =>
    obtain ⟨j, hj, r, rfl⟩ := mem_vars.1 h
    obtain ⟨h', hh'⟩ := exists_ne g
    exact ⟨.cell j r h', by simp [Label.Mem, hh'], mem_blocks.2 hj⟩
  | con j a => exact ⟨.con j, by simp [Label.Mem], mem_blocks.2 h⟩

/-- **The lessons that meet `blocks(T)` are exactly those of `𝓛_T`** (for `|G| ≥ 2`). -/
theorem disjoint_blocks_iff [Nontrivial G] {T : Finset (Fin m)} {ℓ : Label n m G} :
    Disjoint (ports W ℓ) (blocks T) ↔ ¬ Label.InLT W T ℓ :=
  ⟨fun hd h => not_disjoint_blocks_of_inLT h hd, disjoint_blocks_of_not_inLT⟩

/-- A port lies in exactly one lesson of the packing `P_T` if it lies in `a_T`, and in none
otherwise. -/
theorem sum_packLabels_mem {K : Type*} [AddCommMonoid K] [One K] (T : Finset (Fin m))
    (x : Fin n → G) (q : Port m G) :
    ∑ ℓ ∈ packLabels W T x with q ∈ ports W ℓ, (1 : K) = if q ∈ packUnion W T x then 1 else 0 := by
  split_ifs with hq
  · obtain ⟨ℓ₀, hℓ₀, hqℓ₀⟩ := mem_packUnion.1 hq
    refine Finset.sum_eq_single_of_mem ℓ₀ (Finset.mem_filter.2 ⟨hℓ₀, hqℓ₀⟩) fun ℓ hℓ hne => ?_
    obtain ⟨hℓp, hqℓ⟩ := Finset.mem_filter.1 hℓ
    exact absurd hqℓ₀ (Finset.disjoint_left.1 (disjoint_ports_of_agrees (mem_packLabels.1 hℓp).2
      (mem_packLabels.1 hℓ₀).2 hne) hqℓ)
  · refine Finset.sum_eq_zero fun ℓ hℓ => absurd ?_ hq
    obtain ⟨hℓp, hqℓ⟩ := Finset.mem_filter.1 hℓ
    exact mem_packUnion.2 ⟨ℓ, hℓp, hqℓ⟩

/-- **`blocks(T) ⊆ a_T`** (Lemma 1(b)), for every assignment: `c_j` and `σ_j` lie in
`Con(j, x|_j)`, and `e_{v,j,h}` lies in `Con(j, x|_j)` if `h = x_v` and in `Var(v, x_v)`
otherwise. -/
theorem blocks_subset_packUnion (T : Finset (Fin m)) (x : Fin n → G) :
    blocks T ⊆ packUnion W T x := by
  intro q hq
  rw [mem_blocks] at hq
  rw [mem_packUnion]
  cases q with
  | con j =>
    exact ⟨.con j fun r => x (W j r), mem_packLabels.2 ⟨hq, rfl⟩, by simp [Label.Mem]⟩
  | sel j =>
    exact ⟨.con j fun r => x (W j r), mem_packLabels.2 ⟨hq, rfl⟩, by simp [Label.Mem]⟩
  | cell j r h =>
    have hv : W j r ∈ vars W T := mem_vars.2 ⟨j, hq, r, rfl⟩
    by_cases hh : h = x (W j r)
    · exact ⟨.con j fun r => x (W j r), mem_packLabels.2 ⟨hq, rfl⟩, by simp [Label.Mem, hh]⟩
    · exact ⟨.var (W j r) (x (W j r)), mem_packLabels.2 ⟨hv, rfl⟩, by simp [Label.Mem, hh]⟩

/-- The union of the list `packList` is `a_T`. -/
theorem bigU_packList (T : Finset (Fin m)) (x : Fin n → G) :
    bigU (packList W T x) = packUnion W T x := by
  ext q
  simp only [mem_bigU, packList, Finset.mem_toList, Finset.mem_image, mem_packUnion]
  constructor
  · rintro ⟨L, ⟨ℓ, hℓ, rfl⟩, hq⟩
    exact ⟨ℓ, hℓ, hq⟩
  · rintro ⟨ℓ, hℓ, hq⟩
    exact ⟨_, ⟨ℓ, hℓ, rfl⟩, hq⟩

/-- The lessons of `packList` are pairwise disjoint. -/
theorem pairwise_packList (T : Finset (Fin m)) (x : Fin n → G) :
    (packList W T x).Pairwise Disjoint := by
  refine (Finset.nodup_toList _).pairwise_of_forall_ne fun L hL L' hL' hne => ?_
  rw [Finset.mem_toList, Finset.mem_image] at hL hL'
  obtain ⟨ℓ, hℓ, rfl⟩ := hL
  obtain ⟨ℓ', hℓ', rfl⟩ := hL'
  exact disjoint_ports_of_agrees (mem_packLabels.1 hℓ).2 (mem_packLabels.1 hℓ').2
    (fun h => hne (by rw [h]))

/-- If every variable lies in a constraint, distinct assignments have distinct packings of all
constraints: `Con(j, x|_j)` determines `x` on the scope of `j`. -/
theorem packLabels_image_injective (hcov : ∀ v, ∃ j r, W j r = v) {x x' : Fin n → G}
    (h : (packLabels W univ x).image (ports W) = (packLabels W univ x').image (ports W)) :
    x = x' := by
  funext v
  obtain ⟨j, r, rfl⟩ := hcov v
  have hmem : ports W (.con j fun r => x (W j r)) ∈ (packLabels W univ x').image (ports W) := by
    rw [← h]
    exact Finset.mem_image_of_mem _ (mem_packLabels.2 ⟨Finset.mem_univ j, rfl⟩)
  obtain ⟨ℓ, hℓ, he⟩ := Finset.mem_image.1 hmem
  obtain ⟨-, hA⟩ := mem_packLabels.1 hℓ
  have h1 : Port.con j ∈ ports W ℓ := by rw [he]; simp [Label.Mem]
  have h2 : Port.cell j r (x (W j r)) ∈ ports W ℓ := by rw [he]; simp [Label.Mem]
  cases ℓ with
  | var v' g' => simp [Label.Mem] at h1
  | con j' a' =>
    simp only [Label.Agrees] at hA
    simp only [mem_ports, Label.Mem] at h1 h2
    subst h1 hA
    exact h2.2

end Mem

/-- Labels as a sum type, to split sums over labels. -/
def labelEquiv : Label n m G ≃ (Fin n × G) ⊕ (Fin m × (Fin 3 → G)) where
  toFun
    | .var v g => .inl (v, g)
    | .con j a => .inr (j, a)
  invFun
    | .inl p => .var p.1 p.2
    | .inr p => .con p.1 p.2
  left_inv ℓ := by cases ℓ <;> rfl
  right_inv s := by rcases s with ⟨v, g⟩ | ⟨j, a⟩ <;> rfl

omit [DecidableEq G] in
/-- A sum over labels is a sum over the `Var` labels plus a sum over the `Con` labels. -/
theorem sum_label {K : Type*} [AddCommMonoid K] (f : Label n m G → K) :
    ∑ ℓ, f ℓ = ∑ v, ∑ g, f (.var v g) + ∑ j, ∑ a, f (.con j a) := by
  rw [Fintype.sum_equiv labelEquiv f
    (Sum.elim (fun p => f (.var p.1 p.2)) (fun p => f (.con p.1 p.2)))
    (fun ℓ => by cases ℓ <;> rfl), Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  rfl

/-! ## The curriculum `C_b` -/

variable [Group G]

/-- The label names a lesson of `C_b`: every `Var(v, g)`, and `Con(j, a)` for `a ∈ R_{b_j}`. -/
def Label.Valid (b : Fin m → G) : Label n m G → Prop
  | .var _ _ => True
  | .con j a => a 0 * a 1 * a 2 = b j

/-- Validity of a label is decidable. -/
instance (b : Fin m → G) : DecidablePred (Label.Valid (n := n) b) :=
  fun ℓ => by cases ℓ <;> simp only [Label.Valid] <;> infer_instance

/-- The labels of the lessons of `C_b`. -/
def labels (b : Fin m → G) : Finset (Label n m G) := univ.filter (Label.Valid b)

/-- **The instance curriculum `C_b`**: the lessons `Var(v, g)` and `Con(j, a)`, `a ∈ R_{b_j}`, as a
list of port sets without repetition. -/
noncomputable def curriculum (W : Fin m → Fin 3 → Fin n) (b : Fin m → G) :
    List (Finset (Port m G)) :=
  ((labels b).image (ports W)).toList

/-- The assignment `x` satisfies constraint `j`: `x_{W(j,0)} x_{W(j,1)} x_{W(j,2)} = b_j`. -/
def Sat (W : Fin m → Fin 3 → Fin n) (b : Fin m → G) (x : Fin n → G) (j : Fin m) : Prop :=
  x (W j 0) * x (W j 1) * x (W j 2) = b j

/-- The set `T` of constraints is satisfiable. -/
def SatisfiableOn (W : Fin m → Fin 3 → Fin n) (b : Fin m → G) (T : Finset (Fin m)) : Prop :=
  ∃ x : Fin n → G, ∀ j ∈ T, Sat W b x j

/-- The right-hand side `b` is satisfiable. -/
def Satisfiable (W : Fin m → Fin 3 → Fin n) (b : Fin m → G) : Prop :=
  ∃ x : Fin n → G, ∀ j, Sat W b x j

variable {W : Fin m → Fin 3 → Fin n} {b : Fin m → G}

/-- Membership in the labels of `C_b`. -/
@[simp] theorem mem_labels {ℓ : Label n m G} : ℓ ∈ labels b ↔ Label.Valid b ℓ := by
  simp [labels]

/-- Membership in `C_b`. -/
theorem mem_curriculum {L : Finset (Port m G)} :
    L ∈ curriculum W b ↔ ∃ ℓ, Label.Valid b ℓ ∧ ports W ℓ = L := by
  simp [curriculum]

/-- The lessons of `C_b`, as a finset. -/
theorem toFinset_curriculum : (curriculum W b).toFinset = (labels b).image (ports W) :=
  Finset.toList_toFinset _

/-- If `x` satisfies `T`, the packing `P_T` uses only lessons of `C_b`. -/
theorem packLabels_subset_labels {T : Finset (Fin m)} {x : Fin n → G}
    (hx : ∀ j ∈ T, Sat W b x j) : packLabels W T x ⊆ labels b := by
  intro ℓ hℓ
  obtain ⟨hT, hA⟩ := mem_packLabels.1 hℓ
  rw [mem_labels]
  cases ℓ with
  | var v g => trivial
  | con j a =>
    simp only [Label.InLT] at hT
    simp only [Label.Agrees] at hA
    subst hA
    exact hx j hT

/-- **Lemma 1(b).** If `x` satisfies `T`, the packing `P_T` is an exact cover of `a_T` by lessons
of `C_b`. -/
theorem exactCover_packList {T : Finset (Fin m)} {x : Fin n → G} (hx : ∀ j ∈ T, Sat W b x j) :
    ExactCover (curriculum W b) (packUnion W T x) (packList W T x) := by
  refine ⟨List.subperm_of_subset (Finset.nodup_toList _) fun L hL => ?_,
    pairwise_packList T x, bigU_packList T x⟩
  rw [packList, Finset.mem_toList, Finset.mem_image] at hL
  obtain ⟨ℓ, hℓ, rfl⟩ := hL
  exact mem_curriculum.2 ⟨ℓ, mem_labels.1 (packLabels_subset_labels hx hℓ), rfl⟩

/-- **Lemma 1(b).** If `x` satisfies `T`, then `a_T` is a packing union (a lived state). -/
theorem packUnion_mem_arrowA {T : Finset (Fin m)} {x : Fin n → G} (hx : ∀ j ∈ T, Sat W b x j) :
    packUnion W T x ∈ arrowA (curriculum W b) :=
  mem_arrowA_iff.2 ⟨_, exactCover_packList hx⟩

/-! ## Exact traces (Lemma 1) and Corollary 1 -/

/-- The port set `B` is the disjoint union of the traces `L ∩ B` of the lessons `L` of the list
`P`, all taken from `C_b`. -/
def TraceCover (W : Fin m → Fin 3 → Fin n) (b : Fin m → G) (B : Finset (Port m G))
    (P : List (Finset (Port m G))) : Prop :=
  (∀ L ∈ P, L ∈ curriculum W b) ∧ P.Pairwise (fun L L' => Disjoint (L ∩ B) (L' ∩ B)) ∧
    B ⊆ bigU P

/-- **Lemma 1(a), with the `Con` lessons.** If `blocks(T)` is a disjoint union of traces of
lessons of `C_b`, some `x` satisfies `T` with every `Con(j, x|_j)`, `j ∈ T`, in the list. For
`j ∈ T`, the port `c_j` lies in exactly one lesson `Con(j, a^j)` of the list. If `W j r = W j' r'`
with `j, j' ∈ T` but `a^j_r ≠ a^{j'}_{r'}`, the lesson covering `e_{W(j,r),j,a^{j'}_{r'}}` is some
`Var(v, g)` with `g ≠ a^{j'}_{r'}`, whose trace meets that of `Con(j', a^{j'})` at
`e_{v,j',a^{j'}_{r'}}`. So `x_{W j r} := a^j_r` is well defined. -/
theorem exists_sat_of_traceCover {T : Finset (Fin m)} {P : List (Finset (Port m G))}
    (hP : TraceCover W b (blocks T) P) :
    ∃ x : Fin n → G, ∀ j ∈ T, Sat W b x j ∧ ports W (.con j fun r => x (W j r)) ∈ P := by
  obtain ⟨hc, hd, hB⟩ := hP
  have hsymm : Std.Symm fun L L' : Finset (Port m G) =>
      Disjoint (L ∩ blocks T) (L' ∩ blocks T) := ⟨fun _ _ h => h.symm⟩
  have huniq : ∀ L ∈ P, ∀ L' ∈ P, ∀ q ∈ blocks T, q ∈ L → q ∈ L' → L = L' := by
    intro L hL L' hL' q hq hqL hqL'
    by_contra hne
    exact Finset.disjoint_left.1 (hd.forall hL hL' hne)
      (Finset.mem_inter.2 ⟨hqL, hq⟩) (Finset.mem_inter.2 ⟨hqL', hq⟩)
  have hcov : ∀ q ∈ blocks T, ∃ ℓ, Label.Valid b ℓ ∧ ports W ℓ ∈ P ∧ q ∈ ports W ℓ := by
    intro q hq
    obtain ⟨L, hL, hqL⟩ := mem_bigU.1 (hB hq)
    obtain ⟨ℓ, hv, rfl⟩ := mem_curriculum.1 (hc L hL)
    exact ⟨ℓ, hv, hL, hqL⟩
  have hA : ∀ j, ∃ a : Fin 3 → G, j ∈ T → a 0 * a 1 * a 2 = b j ∧ ports W (.con j a) ∈ P := by
    intro j
    by_cases hj : j ∈ T
    · obtain ⟨ℓ, hv, hP, hq⟩ := hcov (.con j) (mem_blocks.2 hj)
      cases ℓ with
      | var v g => simp [Label.Mem] at hq
      | con j' a =>
        simp only [mem_ports, Label.Mem] at hq
        subst hq
        exact ⟨a, fun _ => ⟨hv, hP⟩⟩
    · exact ⟨fun _ => 1, fun h => absurd h hj⟩
  choose A hA using hA
  have hcons : ∀ j ∈ T, ∀ j' ∈ T, ∀ r r', W j r = W j' r' → A j r = A j' r' := by
    intro j hj j' hj' r r' hW
    by_contra hne
    obtain ⟨ℓ, -, hP, hq⟩ := hcov (.cell j r (A j' r')) (mem_blocks.2 hj)
    cases ℓ with
    | var v g =>
      simp only [mem_ports, Label.Mem] at hq
      have h1 : Port.cell j' r' (A j' r') ∈ ports W (.var v g) := by
        simp only [mem_ports, Label.Mem]
        exact ⟨hW ▸ hq.1, hq.2⟩
      have h2 : Port.cell j' r' (A j' r') ∈ ports W (.con j' (A j')) := by
        simp [Label.Mem]
      have h3 : Port.con j' ∈ ports W (.con j' (A j')) := by simp [Label.Mem]
      rw [← huniq _ hP _ (hA j' hj').2 (.cell j' r' (A j' r')) (mem_blocks.2 hj') h1 h2] at h3
      simp [Label.Mem] at h3
    | con j'' a =>
      simp only [mem_ports, Label.Mem] at hq
      obtain ⟨hj'', ha⟩ := hq
      subst hj''
      have he := huniq _ hP _ (hA j hj).2 (.con j) (mem_blocks.2 hj) (by simp [Label.Mem])
        (by simp [Label.Mem])
      have h4 : Port.cell j r (A j' r') ∈ ports W (.con j (A j)) := by
        rw [← he]
        simp [Label.Mem, ha]
      simp only [mem_ports, Label.Mem] at h4
      exact hne h4.2.symm
  let x : Fin n → G := fun v =>
    if h : ∃ jr : Fin m × Fin 3, jr.1 ∈ T ∧ W jr.1 jr.2 = v then A h.choose.1 h.choose.2 else 1
  have hx : ∀ j ∈ T, ∀ r, x (W j r) = A j r := by
    intro j hj r
    have h : ∃ jr : Fin m × Fin 3, jr.1 ∈ T ∧ W jr.1 jr.2 = W j r := ⟨(j, r), hj, rfl⟩
    simp only [x, dite_eq_left h]
    exact hcons _ h.choose_spec.1 _ hj _ _ h.choose_spec.2
  have hxA : ∀ j ∈ T, (fun r => x (W j r)) = A j := fun j hj => funext (hx j hj)
  refine ⟨x, fun j hj => ⟨?_, by rw [hxA j hj]; exact (hA j hj).2⟩⟩
  show x (W j 0) * x (W j 1) * x (W j 2) = b j
  rw [hx j hj, hx j hj, hx j hj]
  exact (hA j hj).1

/-- **Lemma 1(a) (exact traces).** If `blocks(T)` is a disjoint union of traces of lessons of
`C_b`, then `T` is satisfiable. -/
theorem satisfiableOn_of_traceCover {T : Finset (Fin m)} {P : List (Finset (Port m G))}
    (hP : TraceCover W b (blocks T) P) : SatisfiableOn W b T :=
  let ⟨x, hx⟩ := exists_sat_of_traceCover hP
  ⟨x, fun j hj => (hx j hj).1⟩

/-- **Lemma 1(b), traces.** If `x` satisfies `T`, the traces on `blocks(T)` of the lessons of
`P_T` partition `blocks(T)`. -/
theorem traceCover_packList {T : Finset (Fin m)} {x : Fin n → G} (hx : ∀ j ∈ T, Sat W b x j) :
    TraceCover W b (blocks T) (packList W T x) := by
  obtain ⟨hsub, hd, hU⟩ := exactCover_packList hx
  refine ⟨fun L hL => hsub.subset hL, hd.imp fun h => ?_, ?_⟩
  · exact Finset.disjoint_of_subset_left Finset.inter_subset_left
      (Finset.disjoint_of_subset_right Finset.inter_subset_left h)
  · rw [hU]
    exact blocks_subset_packUnion T x

/-- **Lemma 1.** A set `T` of constraints is satisfiable iff `blocks(T)` is a disjoint union of
traces of lessons of `C_b`. -/
theorem satisfiableOn_iff_traceCover {T : Finset (Fin m)} :
    SatisfiableOn W b T ↔ ∃ P, TraceCover W b (blocks T) P :=
  ⟨fun ⟨_, hx⟩ => ⟨_, traceCover_packList hx⟩, fun ⟨_, hP⟩ => satisfiableOn_of_traceCover hP⟩

omit [DecidableEq G] [Group G] in
/-- The blocks of all constraints cover all ports. -/
theorem blocks_univ : blocks (univ : Finset (Fin m)) = (univ : Finset (Port m G)) := by
  ext q
  simp [mem_blocks]

/-- An exact cover of all ports by `C_b` is a trace cover of `blocks(univ)`. -/
theorem traceCover_univ_of_exactCover {P : List (Finset (Port m G))}
    (hP : ExactCover (curriculum W b) univ P) : TraceCover W b (blocks univ) P := by
  obtain ⟨hsub, hd, hU⟩ := hP
  exact ⟨fun L hL => hsub.subset hL, hd.imp fun h => Finset.disjoint_of_subset_left
    Finset.inter_subset_left (Finset.disjoint_of_subset_right Finset.inter_subset_left h),
    by rw [hU]; exact Finset.subset_univ _⟩

/-- **Corollary 1.** `C_b` has an exact cover of all ports iff `b` is satisfiable. -/
theorem satisfiable_iff_exists_exactCover :
    Satisfiable W b ↔ ∃ P, ExactCover (curriculum W b) univ P := by
  constructor
  · rintro ⟨x, hx⟩
    have hx' : ∀ j ∈ (univ : Finset (Fin m)), Sat W b x j := fun j _ => hx j
    have he : packUnion W univ x = univ :=
      Finset.eq_univ_of_forall fun q => blocks_subset_packUnion univ x (by simp [mem_blocks])
    exact ⟨_, he ▸ exactCover_packList hx'⟩
  · rintro ⟨P, hP⟩
    obtain ⟨x, hx⟩ := satisfiableOn_of_traceCover (traceCover_univ_of_exactCover hP)
    exact ⟨x, fun j => hx j (Finset.mem_univ j)⟩

/-- **Corollary 1, invariants.** `C_b` has an invariant iff `b` is unsatisfiable
(`ArrowInvariant.exists_invariant_iff`). -/
theorem exists_invariant_iff_not_satisfiable :
    (∃ I, Invariant (curriculum W b) I) ↔ ¬ Satisfiable W b := by
  rw [exists_invariant_iff, satisfiable_iff_exists_exactCover]

/-- If every variable lies in a constraint and `|G| ≥ 2`, every lesson of `C_b` is nonempty. -/
theorem nonempty_of_mem_curriculum [Nontrivial G] (hcov : ∀ v, ∃ j r, W j r = v)
    {L : Finset (Port m G)} (hL : L ∈ curriculum W b) : L.Nonempty := by
  obtain ⟨ℓ, -, rfl⟩ := mem_curriculum.1 hL
  cases ℓ with
  | var v g =>
    obtain ⟨j, r, rfl⟩ := hcov v
    obtain ⟨h, hh⟩ := exists_ne g
    exact ⟨.cell j r h, by simp [Label.Mem, hh]⟩
  | con j a => exact ⟨.con j, by simp [Label.Mem]⟩

/-- **Corollary 1, correspondence.** If every variable lies in a constraint and `|G| ≥ 2`, the
exact covers of all ports by `C_b` are exactly the lists without repetition of the lessons of the
packing `P_[m]` of a solution. With `packLabels_image_injective`, exact covers (up to order) and
solutions correspond bijectively. -/
theorem exactCover_iff_packLabels [Nontrivial G] (hcov : ∀ v, ∃ j r, W j r = v)
    {P : List (Finset (Port m G))} :
    ExactCover (curriculum W b) univ P ↔ P.Nodup ∧
      ∃ x : Fin n → G, (∀ j, Sat W b x j) ∧ P.toFinset = (packLabels W univ x).image (ports W) := by
  constructor
  · intro hP
    obtain ⟨x, hx⟩ := exists_sat_of_traceCover (traceCover_univ_of_exactCover hP)
    obtain ⟨hsub, hd, hU⟩ := hP
    have hne : ∀ L ∈ P, L.Nonempty := fun L hL => nonempty_of_mem_curriculum hcov (hsub.subset hL)
    have huniq : ∀ L ∈ P, ∀ L' ∈ P, ∀ q, q ∈ L → q ∈ L' → L = L' := by
      intro L hL L' hL' q hqL hqL'
      by_contra hLL
      exact Finset.disjoint_left.1 (hd.forall hL hL' hLL) hqL hqL'
    have hcon : ∀ j, ports W (.con j fun r => x (W j r)) ∈ P :=
      fun j => (hx j (Finset.mem_univ j)).2
    have hvar : ∀ L ∈ P, ∀ v g, L = ports W (.var v g) → L.Nonempty → g = x v := by
      intro L hL v g hLv hLne
      obtain ⟨q, hq⟩ := hLne
      rw [hLv, mem_ports] at hq
      cases q <;> simp only [Label.Mem] at hq
      rename_i j r h
      by_contra hgx
      have h1 : Port.cell j r (x v) ∈ L := by
        rw [hLv]; simp [Label.Mem, hq.1, Ne.symm hgx]
      have h2 : Port.cell j r (x v) ∈ ports W (.con j fun r => x (W j r)) := by
        simp [Label.Mem, hq.1]
      have h3 : Port.con j ∈ ports W (.con j fun r => x (W j r)) := by simp [Label.Mem]
      rw [← huniq _ hL _ (hcon j) _ h1 h2, hLv] at h3
      simp [Label.Mem] at h3
    refine ⟨hd.imp_of_mem fun {L L'} hL _ hLL' he => ?_, x, fun j => (hx j (Finset.mem_univ j)).1,
      Finset.ext fun L => ?_⟩
    · subst he
      obtain ⟨q, hq⟩ := hne L hL
      exact Finset.disjoint_left.1 hLL' hq hq
    · rw [List.mem_toFinset, Finset.mem_image]
      constructor
      · intro hL
        obtain ⟨ℓ, -, rfl⟩ := mem_curriculum.1 (hsub.subset hL)
        cases ℓ with
        | var v g =>
          have hg := hvar _ hL v g rfl (hne _ hL)
          obtain ⟨j, r, hjr⟩ := hcov v
          exact ⟨.var v g, mem_packLabels.2 ⟨mem_vars.2 ⟨j, Finset.mem_univ j, r, hjr⟩, hg⟩, rfl⟩
        | con j a =>
          have he := huniq _ hL _ (hcon j) (.con j) (by simp [Label.Mem]) (by simp [Label.Mem])
          exact ⟨.con j fun r => x (W j r), mem_packLabels.2 ⟨Finset.mem_univ j, rfl⟩, he.symm⟩
      · rintro ⟨ℓ, hℓ, rfl⟩
        obtain ⟨-, hA⟩ := mem_packLabels.1 hℓ
        cases ℓ with
        | var v g =>
          simp only [Label.Agrees] at hA
          subst hA
          obtain ⟨j, r, rfl⟩ := hcov v
          obtain ⟨h, hh⟩ := exists_ne (x (W j r))
          have hq : Port.cell j r h ∈ bigU P := by rw [hU]; exact Finset.mem_univ _
          obtain ⟨L, hL, hqL⟩ := mem_bigU.1 hq
          obtain ⟨ℓ', -, rfl⟩ := mem_curriculum.1 (hsub.subset hL)
          cases ℓ' with
          | var v' g' =>
            have hg' := hvar _ hL v' g' rfl ⟨_, hqL⟩
            simp only [mem_ports, Label.Mem] at hqL
            obtain ⟨hv', -⟩ := hqL
            subst hv' hg'
            exact hL
          | con j' a' =>
            simp only [mem_ports, Label.Mem] at hqL
            obtain ⟨rfl, ha'⟩ := hqL
            have he := huniq _ hL _ (hcon j) (.con j) (by simp [Label.Mem]) (by simp [Label.Mem])
            have h4 : Port.cell j r h ∈ ports W (.con j fun r => x (W j r)) := by
              rw [← he]; simp [Label.Mem, ha']
            simp [Label.Mem] at h4
            exact absurd h4 hh
        | con j a =>
          simp only [Label.Agrees] at hA
          subst hA
          exact hcon j
  · rintro ⟨hnd, x, hx, hP⟩
    have hx' : ∀ j ∈ (univ : Finset (Fin m)), Sat W b x j := fun j _ => hx j
    have he : packUnion W univ x = univ :=
      Finset.eq_univ_of_forall fun q => blocks_subset_packUnion univ x (by simp [mem_blocks])
    have hperm : P.Perm (packList W univ x) := by
      rw [packList, List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)]
      intro L
      rw [← List.mem_toFinset, hP, Finset.mem_toList]
    obtain ⟨hsub, hd, hU⟩ := he ▸ exactCover_packList hx'
    exact ⟨hperm.subperm.trans hsub, (hperm.pairwise_iff fun h => h.symm).2 hd,
      (bigU_perm hperm).trans hU⟩

/-! ## Local integrality (Lemma 5) and the phase condition (Step 5) -/

section Integrality

variable {K : Type*} [Field K]

/-- **Lemma 5 (local integrality).** Assume `Hom(G, K) = 0` and let `x` satisfy `T`. The cover
equations of all ports have a solution `y` over `K`, indexed by the labels of `C_b`, that is the
indicator of the packing `P_T` on `𝓛_T`. Take `y(Var(v, g)) = [g = x_v]` for every `v`; on
`Con(j, ·)`, the point mass at `x|_j` for `j ∈ T`, and for `j ∉ T` a weighting of `R_{b_j}` with
marginals `(δ_{x_{W(j,0)}}, δ_{x_{W(j,1)}}, δ_{x_{W(j,2)}})` (Lemma 4). -/
theorem local_integrality (hG : NoHom G K) {T : Finset (Fin m)} {x : Fin n → G}
    (hx : ∀ j ∈ T, Sat W b x j) :
    ∃ y : Label n m G → K,
      (∀ q : Port m G, ∑ ℓ ∈ labels b with q ∈ ports W ℓ, y ℓ = 1) ∧
      ∀ ℓ, Label.InLT W T ℓ → y ℓ = if Label.Agrees W x ℓ then 1 else 0 := by
  have hz : ∀ j, ∃ z : (Fin 3 → G) → K, ∀ r h,
      ∑ a ∈ triples (b j) with a r = h, z a = if h = x (W j r) then 1 else 0 := fun j =>
    exists_marginal hG (b j) (fun q => if q.2 = x (W j q.1) then 1 else 0)
      (fun r => by simp)
  choose z hz using hz
  let y : Label n m G → K := fun ℓ => match ℓ with
    | .var v g => if g = x v then 1 else 0
    | .con j a => if j ∈ T then (if a = fun r => x (W j r) then 1 else 0) else z j a
  have hmarg : ∀ j r h, ∑ a ∈ triples (b j) with a r = h, y (.con j a) =
      if h = x (W j r) then 1 else 0 := by
    intro j r h
    by_cases hj : j ∈ T
    · simp only [y, hj, ite_true]
      rw [Finset.sum_ite_eq']
      have hs := hx j hj
      simp only [Sat] at hs
      simp [mem_triples, hs, eq_comm]
    · simp only [y, hj, ite_false]
      exact hz j r h
  have htot : ∀ j, ∑ a ∈ triples (b j), y (.con j a) = 1 := by
    intro j
    rw [← Finset.sum_fiberwise (triples (b j)) (fun a => a 0)]
    simp only [hmarg j 0]
    simp
  refine ⟨y, fun q => ?_, fun ℓ hℓ => ?_⟩
  · rw [labels, Finset.filter_filter, Finset.sum_filter, sum_label]
    cases q with
    | con j =>
      simp only [mem_ports, Label.Mem, Label.Valid, and_false, ite_false, Finset.sum_const_zero,
        zero_add]
      rw [Finset.sum_eq_single j (fun j' _ hj' => Finset.sum_eq_zero fun a _ => by
        simp [Ne.symm hj']) (by simp)]
      refine Eq.trans ?_ (htot j)
      rw [triples, Finset.sum_filter]
      simp
    | sel j =>
      simp only [mem_ports, Label.Mem, Label.Valid, and_false, ite_false, Finset.sum_const_zero,
        zero_add]
      rw [Finset.sum_eq_single j (fun j' _ hj' => Finset.sum_eq_zero fun a _ => by
        simp [Ne.symm hj']) (by simp)]
      refine Eq.trans ?_ (htot j)
      rw [triples, Finset.sum_filter]
      simp
    | cell j r h =>
      simp only [mem_ports, Label.Mem, Label.Valid, true_and]
      have hvar : ∑ v, ∑ g, (if W j r = v ∧ h ≠ g then y (.var v g) else 0) =
          if h = x (W j r) then 0 else 1 := by
        rw [Finset.sum_eq_single (W j r) (fun v _ hv => Finset.sum_eq_zero fun g _ => by
          simp [Ne.symm hv]) (by simp)]
        rw [Finset.sum_eq_single (x (W j r)) (fun g _ hg => by simp [y, hg]) (by simp)]
        by_cases hh : h = x (W j r) <;> simp [y, hh]
      have hcon : ∑ j', ∑ a, (if a 0 * a 1 * a 2 = b j' ∧ j = j' ∧ h = a r then
          y (.con j' a) else 0) = if h = x (W j r) then 1 else 0 := by
        rw [Finset.sum_eq_single j (fun j' _ hj' => Finset.sum_eq_zero fun a _ => by
          simp [Ne.symm hj']) (by simp)]
        rw [← hmarg j r h, triples, Finset.filter_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [eq_comm]
      rw [hvar, hcon]
      by_cases hh : h = x (W j r) <;> simp [hh]
  · cases ℓ with
    | var v g => rfl
    | con j a =>
      simp only [Label.InLT] at hℓ
      simp [y, hℓ, Label.Agrees]

/-- **Lemma 5 for `T = ∅`.** If `Hom(G, K) = 0`, the cover equations of all ports by `C_b` are
solvable over `K`. -/
theorem coverEq_univ (hG : NoHom G K) : CoverEq K (curriculum W b) univ := by
  obtain ⟨y, hy, -⟩ := local_integrality (W := W) (b := b) hG (T := ∅) (x := fun _ => 1)
    (fun j hj => absurd hj (Finset.notMem_empty j))
  rw [coverEq_univ_iff]
  refine ⟨pushWeight (labels b) (ports W) y, fun q => ?_⟩
  rw [toFinset_curriculum, sum_pushWeight]
  exact hy q

/-- **Rung S1 fails for `C_b`.** If `Hom(G, K) = 0`, no subspace candidate `subInv u V` is an
invariant of `C_b`, for any module, linear map and submodule
(`LinearInvariant.not_invariant_subInv_of_coverEq`). -/
theorem not_invariant_subInv (hG : NoHom G K) {M : Type*} [AddCommMonoid M] [Module K M]
    (u : (Port m G → K) →ₗ[K] M) (V : Submodule K M) :
    ¬ Invariant (curriculum W b) (subInv u V) :=
  not_invariant_subInv_of_coverEq (coverEq_univ hG) u V

/-- **Step 5 (phase condition).** If `Hom(G, K) = 0` and `x` satisfies `T`, then
`1_{univ \ a_T} = ∑ y_L 1_L` over lessons `L` of `C_b` disjoint from `blocks(T)`. Lemma 5 gives
`1 = ∑_L y_L 1_L` with `y` the indicator of `P_T` on `𝓛_T`; the lessons of `P_T` partition `a_T`,
and the lessons outside `𝓛_T` avoid `blocks(T)`. -/
theorem phaseEq_packUnion (hG : NoHom G K) {T : Finset (Fin m)} {x : Fin n → G}
    (hx : ∀ j ∈ T, Sat W b x j) :
    PhaseEq K (curriculum W b) (blocks T) (packUnion W T x) := by
  obtain ⟨y, hy, hLT⟩ := local_integrality hG hx
  let y' : Label n m G → K := fun ℓ => if Label.InLT W T ℓ then 0 else y ℓ
  refine ⟨pushWeight (labels b) (ports W) y', fun q => ?_⟩
  rw [toFinset_curriculum, sum_pushWeight]
  have h1 : ∑ ℓ ∈ labels b with (Disjoint (ports W ℓ) (blocks T) ∧ q ∈ ports W ℓ), y' ℓ =
      ∑ ℓ ∈ labels b with q ∈ ports W ℓ, y' ℓ := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    by_cases hℓ : Label.InLT W T ℓ
    · simp [y', hℓ]
    · simp [disjoint_blocks_of_not_inLT hℓ]
  have h2 : ∑ ℓ ∈ labels b with q ∈ ports W ℓ, y ℓ =
      (∑ ℓ ∈ labels b with q ∈ ports W ℓ, y' ℓ) +
        ∑ ℓ ∈ labels b with (q ∈ ports W ℓ ∧ Label.InLT W T ℓ), y ℓ := by
    rw [← Finset.filter_filter, Finset.sum_filter (Label.InLT W T), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    by_cases hℓ : Label.InLT W T ℓ <;> simp [y', hℓ]
  have h3 : ∑ ℓ ∈ labels b with (q ∈ ports W ℓ ∧ Label.InLT W T ℓ), y ℓ =
      if q ∈ packUnion W T x then 1 else 0 := by
    rw [← sum_packLabels_mem T x q]
    rw [Finset.sum_congr rfl fun ℓ hℓ => hLT ℓ (Finset.mem_filter.1 hℓ).2.2, ← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun ℓ => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter, mem_packLabels]
    constructor
    · rintro ⟨⟨-, hq, hT⟩, hA⟩
      exact ⟨⟨hT, hA⟩, hq⟩
    · rintro ⟨⟨hT, hA⟩, hq⟩
      exact ⟨⟨packLabels_subset_labels hx (mem_packLabels.2 ⟨hT, hA⟩), hq, hT⟩, hA⟩
  rw [h1]
  have h4 := hy q
  rw [h2, h3] at h4
  split_ifs at h4 ⊢ <;> linear_combination h4

/-- **The cover-equation form of (Φ) fails.** If a constraint `j ∉ T` has its whole scope in
`vars(T)` and `x` violates it, the cover equations of `univ \ a_T` by lessons inside
`univ \ a_T` have no solution, over any field: `c_j ∉ a_T`, and a lesson `Con(j, a)` inside
`univ \ a_T` must have `a = x|_j`, since `Var(W(j,r), x_{W(j,r)}) ⊆ a_T` holds every other cell. -/
theorem not_coverEq_compl_packUnion {T : Finset (Fin m)} {x : Fin n → G} {j : Fin m}
    (hjT : j ∉ T) (hj : ∀ r, W j r ∈ vars W T) (hsat : ¬ Sat W b x j) :
    ¬ CoverEq K (curriculum W b) (univ \ packUnion W T x) := by
  rintro ⟨y, hy⟩
  have hq : Port.con j ∈ univ \ packUnion W T x := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_packUnion, not_exists, not_and]
    intro ℓ hℓ hqℓ
    obtain ⟨hT, -⟩ := mem_packLabels.1 hℓ
    cases ℓ with
    | var v g => simp [Label.Mem] at hqℓ
    | con j' a =>
      simp only [mem_ports, Label.Mem] at hqℓ
      simp only [Label.InLT] at hT
      exact hjT (hqℓ ▸ hT)
  have h0 := hy _ hq
  rw [Finset.sum_eq_zero] at h0
  · exact zero_ne_one h0
  · intro L hL
    exfalso
    obtain ⟨hLc, hLU, hqL⟩ := Finset.mem_filter.1 hL
    obtain ⟨ℓ, hv, rfl⟩ := mem_curriculum.1 (List.mem_toFinset.1 hLc)
    cases ℓ with
    | var v g => simp [Label.Mem] at hqL
    | con j' a =>
      simp only [mem_ports, Label.Mem] at hqL
      subst hqL
      apply hsat
      have ha : ∀ r, a r = x (W j r) := by
        intro r
        by_contra hne
        have hcell : Port.cell j r (a r) ∈ ports W (.con j a) := by simp [Label.Mem]
        have hmem := Finset.mem_sdiff.1 (hLU hcell)
        exact hmem.2 (mem_packUnion.2 ⟨.var (W j r) (x (W j r)),
          mem_packLabels.2 ⟨hj r, rfl⟩, by simp [Label.Mem, hne]⟩)
      simp only [Label.Valid] at hv
      show x (W j 0) * x (W j 1) * x (W j 2) = b j
      rw [← ha 0, ← ha 1, ← ha 2]
      exact hv

end Integrality

/-! ## The walk for `C_b` -/

section Walk

variable {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommMonoid M] [Module (ZMod p) M]

/-- **Steps 3–6 for `C_b`.** Over `ZMod p` with `Hom(G, ZMod p) = 0`, let `x` satisfy `T` and let
the frozen ports `Z` lie in `blocks(T)`. If every frozen step from `a_T` is realisable, no pullback
`feat u ⁻¹' S` is an invariant of `C_b`, whatever the set `S`: `a_T` is a packing union containing
`Z` (Lemma 1(b)), and the phase condition holds (Step 5). -/
theorem not_invariant_preimage_of_realisableFrozen (hG : NoHom G (ZMod p))
    {T : Finset (Fin m)} {x : Fin n → G} (hx : ∀ j ∈ T, Sat W b x j)
    {Z : Finset (Port m G)} (hZ : Z ⊆ blocks T) (u : (Port m G → ZMod p) →ₗ[ZMod p] M)
    (hr : RealisableFrozen (curriculum W b) (feat u) Z (packUnion W T x)) (S : Set M) :
    ¬ Invariant (curriculum W b) (feat u ⁻¹' S) :=
  not_invariant_preimage_frozen_phase_zmod u (packUnion_mem_arrowA hx) hr
    ((phaseEq_packUnion hG hx).mono hZ) S

/-- `T₀(Z)`: the constraints whose block meets the port set `Z`. -/
def touched (Z : Finset (Port m G)) : Finset (Fin m) := Z.image Port.constraint

omit [DecidableEq G] [Group G] in
/-- `Z ⊆ blocks(T₀(Z))`. -/
theorem subset_blocks_touched (Z : Finset (Port m G)) : Z ⊆ blocks (touched Z) := fun _ hq =>
  mem_blocks.2 (Finset.mem_image_of_mem _ hq)

omit [DecidableEq G] [Fintype G] [Group G] in
/-- `|T₀(Z)| ≤ |Z|`. -/
theorem card_touched_le (Z : Finset (Port m G)) : (touched Z).card ≤ Z.card :=
  Finset.card_image_le

/-- **Steps 3–6 for `C_b`, from property (R).** Over `ZMod p` with `Hom(G, ZMod p) = 0`, if the
frozen ports `Z` satisfy (R) and the constraints `T₀(Z)` whose blocks meet `Z` are satisfiable, no
pullback `feat u ⁻¹' S` is an invariant of `C_b`, whatever `S`. -/
theorem not_invariant_preimage_of_sumsCover (hG : NoHom G (ZMod p)) {Z : Finset (Port m G)}
    (hT : SatisfiableOn W b (touched Z)) (u : (Port m G → ZMod p) →ₗ[ZMod p] M)
    (hR : SumsCover (curriculum W b) u Z) (S : Set M) :
    ¬ Invariant (curriculum W b) (feat u ⁻¹' S) := by
  obtain ⟨x, hx⟩ := hT
  exact not_invariant_preimage_of_sumsCover_zmod u (packUnion_mem_arrowA hx)
    ((subset_blocks_touched Z).trans (blocks_subset_packUnion _ x)) hR
    ((phaseEq_packUnion hG hx).mono (subset_blocks_touched Z)) S

/-- **Steps 3–6 with the satisfiability width.** If every set of at most `s` constraints is
satisfiable, `Hom(G, ZMod p) = 0`, the frozen ports `Z` satisfy (R) and their blocks belong to at
most `s` constraints, no pullback `feat u ⁻¹' S` is an invariant of `C_b`. -/
theorem not_invariant_preimage_of_width (hG : NoHom G (ZMod p)) {s : ℕ}
    (hs : ∀ T : Finset (Fin m), T.card ≤ s → SatisfiableOn W b T) {Z : Finset (Port m G)}
    (hZ : (touched Z).card ≤ s) (u : (Port m G → ZMod p) →ₗ[ZMod p] M)
    (hR : SumsCover (curriculum W b) u Z) (S : Set M) :
    ¬ Invariant (curriculum W b) (feat u ⁻¹' S) :=
  not_invariant_preimage_of_sumsCover hG (hs _ hZ) u hR S

end Walk

end Host

/-! ## A counterexample to the cover-equation form of (Φ) -/

section Counterexample

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] [Nontrivial G] {K : Type*} [Field K]

/-- **For every nontrivial `G` and every field, the cover equations of `univ \ a_T` can be
unsolvable.** Take two constraints on the scope `(0, 1, 2)` with right-hand sides `1` and `g ≠ 1`,
`T = {0}` and `x = 1`. -/
theorem exists_not_coverEq_compl_packUnion :
    ∃ (W : Fin 2 → Fin 3 → Fin 3) (b : Fin 2 → G) (T : Finset (Fin 2)) (x : Fin 3 → G),
      (∀ j, Function.Injective (W j)) ∧ (∀ j ∈ T, Sat W b x j) ∧
        ¬ CoverEq K (curriculum W b) (univ \ packUnion W T x) := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  refine ⟨fun _ r => r, ![1, g], {0}, fun _ => 1, fun _ _ _ h => h, ?_, ?_⟩
  · intro j hj
    rw [Finset.mem_singleton] at hj
    subst hj
    simp [Sat]
  · refine not_coverEq_compl_packUnion (j := 1) (by decide)
      (fun r => mem_vars.2 ⟨0, Finset.mem_singleton_self 0, r, rfl⟩) ?_
    simp [Sat, Ne.symm hg]

end Counterexample

end GadgetCurriculum
