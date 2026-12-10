import RankClosure
import Mathlib.Data.ENat.BigOperators

/-! # Peeling, counting `k`-wise uniformity and the counting bound for cuts of a group system

This file formalises the group-free route to the uniformity property (K), refereed: the
peeling count (PEEL), the order independence of peeling, the counting form of `k`-wise
uniformity of the boundary projections, the counting bound of two-sided (K_peel), and
Lemmas 1–3 on closing costs in the universal cover. It works in the instance system of
`GadgetCurriculum.lean` (namespace `GadgetCurriculum`) and reuses its `Sat` and `vars`, and
`varDegree` from `RankClosure.lean`.

Setting. `G` is a group (finite, with decidable equality, for the counts), the host has `m`
constraints over `n` variables with scopes `W : Fin m → Fin 3 → Fin n`, and `b : Fin m → G` is a
right-hand side: constraint `j` reads `x (W j 0) * x (W j 1) * x (W j 2) = b j` (`Sat W b x j`).
For a set `I` of constraints, `degIn W I v` is the `I`-degree of `v` (the number of constraints
of `I` whose scope contains `v`) and `privates W I` is `P(I)`, the variables of `I`-degree `1`.
For a cut `J`, `boundary W J` is `∂J = vars(J) ∩ vars(Jᶜ)` (`boundary_compl` : `∂(Jᶜ) = ∂J`).
`PeelsRel W K J` (inductive) : `J` empties by repeatedly removing a constraint `j` that has a
variable `v ∉ K` lying in no other remaining constraint. `extensions W b J F x` : the assignments
equal to `x` off `F` that satisfy `J`; with `F = vars(J) ∖ K` these are the solutions of `J`
extending `x|_K`. `solSet W b J` is `Sat(J)`, the solutions of `J` on `vars(J)`, each extended by
`1` outside `vars(J)`; `fibre W b J K x` is its fibre over `x|_K`. `KPeel W S k` is `d_S > k`:
every nonempty `I ⊆ S` with `P(I) ⊆ ∂S` has more than `k` private variables.

Main results
1. (PEEL). `card_extensions_eq` : if every scope of `J` is injective and `J` peels relative to
   `K`, every `x` has exactly `|G|^{|vars(J) ∖ K| − |J|}` extensions to a solution of `J`, for
   every group `G` and every `b`; `card_extensions_mul` is the product form, free on any
   `F ⊇ vars(J) ∖ K`. The only group fact used is the latin property of each position of
   `x₀x₁x₂ = β` (`existsUnique_update_mul`, `existsUnique_sat_update`). `PeelsRel.card_le` : each
   peeling step consumes a private variable outside `K`, so `|J| ≤ |vars(J) ∖ K|`.
2. Order independence. `peelsRel_iff` : `J` peels relative to `K` iff no nonempty `I ⊆ J` has
   `P(I) ⊆ K`; `PeelsRel.mono`. `kPeel_iff` : `d_S > k` iff `S` peels relative to every
   `K ⊆ ∂S` with `|K| ≤ k`.
3. Counting `k`-wise uniformity. `card_fibre`, `card_fibre_mul_pow` : if `K ⊆ vars(J)` and `J`
   peels relative to `K`, every fibre of `Sat(J)` over `G^K` has `|Sat(J)| / |G|^{|K|}` points.
   `boundary_kwise_uniform` : if `J` peels relative to every `K ⊆ ∂J` with `|K| ≤ k`, then for
   each such `K` every `x|_K` has the same number of extensions in `Sat(J)`.
   `bilateral_kwise_uniform` : under bilateral (K_peel) (`d_J, d_{Jᶜ} > k`) both boundary
   projections are `k`-wise uniform in this sense and both `Sat`s are nonempty (`card_solSet`).
4. The counting bound. `counting_bound` : if `k ≤ |∂J|` and both `J` and `Jᶜ` peel relative to
   every `K ⊆ ∂J` with `|K| ≤ k`, then `m + 2k ≤ n + |∂J|`. `lt_card_boundary`,
   `counting_bound_of_degree` : with all degrees `≥ 2` and `m ≥ 1` the hypothesis `k ≤ |∂J|`
   follows (`privates_subset_boundary`). `counting_bound_regular`, `counting_bound_kPeel` : on a
   nonempty host where every variable has degree `4`, `n + 6k ≤ 3|∂J|`, i.e.
   `|∂J| ≥ n/3 + 2k`. Degree sums: `sum_varDegree_le` (`∑ d_v ≤ 3m`), `sum_varDegree`
   (`= 3m` with injective scopes), `four_mul_le_of_regular`.
5. Lemma 1 (`d_S ≤ L_S`). `closeCost W S` : the closing costs `c(v, j)`, the greatest fixed point
   of the closing operator `closeOp` on `ℕ∞` (`1` on the boundary, `min_{j' ∋ v, j' ≠ j} s(v, j')`
   at a free variable, with `s(v, j') = sideSum`); `cost W S j = ∑_{v ∈ j} c(v, j)`;
   `Lside W S = min_{j ∈ S} cost(j)`. `Closes` : finite closing trees in the universal cover
   (derivations), with their host constraints, boundary leaves and cost; `treeCost_le_closeCost`
   : every finite closing cost is realised by a closing tree; `Closes.inv`, `glue`,
   `exists_stuck_of_closes` : the projection of a cover stuck tree is a nonempty stuck set whose
   private variables are leaves; `exists_stuck_of_cost_le`, `lt_cost_of_kPeel`,
   `lt_Lside_of_kPeel` : `d_S > k ⇒ L_S > k`.
6. Lemmas 2–3. `freeVars` (`F_S`), `IsCore`, `cores`, `terminals`, `scaleTerminals` (terminals
   `T` of scale `θ`: `θ/2 ≤ c(T, j) < θ` at some `j ∋ T`), `Dset` (`D(j)`), `Deficient`.
   `le_closeCost_of_core`, `exists_bad_of_terminal` (Lemma 2 for cores and terminals),
   `Dset_nonempty` (2(b)), `exists_scale_of_deficient` (2(d)), and `lemma3` : with injective
   scopes, all degrees `4`, `θ ≥ 3` and `L_S ≥ 3θ − 2`,
   `2|S| + 2τ_S ≤ 4|F_S| + 3τ_{S,θ}`, i.e. `|S| ≤ 2|F_S| − τ_S + (3/2)τ_{S,θ}`.
7. What Lemma 3 gives on both sides. `boundary_bound` : with injective scopes, all degrees `4`,
   `θ ≥ 3` and `L_J, L_{Jᶜ} ≥ 3θ − 2`, `12|∂J| + 6τ ≤ 4n + 9τ_θ` (`τ`, `τ_θ` summed over the two
   sides). `three_mul_boundary_le_of_scale` : if moreover `3τ_θ ≤ 2τ`, then `|∂J| ≤ n/3`.
   `boundary_bound_three` : unconditionally, `L_J, L_{Jᶜ} ≥ 7` give `|∂J| ≤ n/3 + τ/4`, with `τ`
   the terminals at `θ = 3` (on paper, the free variables with `s₁ = 2`). `corollaryA_count` :
   on a nonempty such host, a cut with `d_J, d_{Jᶜ} ≥ 13` has `6τ + 288 ≤ 9τ₅` at the threshold
   `5`; `corollaryA_of_scale` : so `min(d_J, d_{Jᶜ}) ≤ 12` on every cut with `3τ₅ ≤ 2τ`.

Comparison with the paper. (PEEL) assumes injective scopes only on `J`, any `K` (not necessarily
inside `∂J`), and is a count, with no probability. `k`-wise uniformity is stated as equal fibre
sizes of `Sat(J)` over `G^K`, equivalently `|fibre| · |G|^{|K|} = |Sat(J)|`. The counting bound
needs `k ≤ |∂J|`, derived on paper from `|∂J| ≥ d_S > k` using `P(S) ⊆ ∂J` and `S ≠ ∅`; here this
is `lt_card_boundary` (all degrees `≥ 2`, a nonempty side). Without it the bound fails on the
empty host (`n = m = 0`, every `k`). The degree-`4` form only uses `4n ≤ 3m`, so it needs no
injective scopes; neither does Lemma 1. Closing costs on paper are "the least fixed point (min over
finite closing trees)": in the pointwise order of `ℕ∞` this is the greatest fixed point
(`OrderHom.gfp`), and only the inequality `tree cost ≤ c(v, j)` is proved, which is what Lemma 1
uses. Lemmas 2–3 are those of the paper, for degree `4`, with the scale defined through `c(T, j)`.

Not formalised. Theorem A as stated (`min(L_J, L_{Jᶜ}) ≥ 13 ⇒ |∂J| ≤ n/3` on 4-regular hosts
with injective scopes) is false, and its proof has a gap. The step "θ minimising `τ_θ`, `≤ τ/2`"
uses one `τ` for `θ = 3` and `θ = 5`, but `τ_S` depends on `θ`. Every `s(v, j)` is at least `2`,
so at `θ = 3` all terminals have scale `3` and Lemma 3 only gives `|S| ≤ 2|F_S| + τ_S/2`; at
`θ = 5` it needs `3τ₅ ≤ 2τ` (`three_mul_boundary_le_of_scale`). Counterexample (checked
numerically outside Lean with two independent implementations of the closing costs, the paper's
definition): for `N` divisible by `4`, a 4-regular host with injective scopes, `n = 2919N/4`, and a
cut with `L_J = 13`, `L_{Jᶜ} = ∞` and `3|∂J| = n + 3N/4`. Side `J` has free variables with
`s₁ = 2, 3, 4` (`N`, `3N`, `9N` of them, chained by their bad constraints `(T, b, b')`,
`(T₃, b, T)`, `(T₄, b, T₃)`), `27N` cores each in one deficient constraint `(w, b, T₄)` and `81N`
free variables `u` in constraints `(w, u, b)` and in a cubic graph of constraints `(u, u', b)`
(`b` boundary variables). Side `Jᶜ` has only constraints with exactly one boundary variable, and
every boundary variable has `J`-degree `1`. So `boundary_bound_three` is tight, and Corollary A
(`min(d_J, d_{Jᶜ}) ≤ 12` on every 4-regular host) is not proved here: it is neither proved nor
refuted. `corollaryA_count` states what its argument still gives. Also not formalised: the
general-degree form of Theorem A, the refinements (`m₂ + 2m₃ ≥ m₀ + 8k`, §2.2), Lemma 4,
Theorems B and C and Corollary B′.
-/

namespace KUniform

open Finset GadgetCurriculum

section Combinatorics

variable {n m : ℕ} (W : Fin m → Fin 3 → Fin n)

/-- The `I`-degree of `v`: the number of constraints of `I` whose scope contains `v`. -/
def degIn (I : Finset (Fin m)) (v : Fin n) : ℕ :=
  (I.filter fun j => ∃ r, W j r = v).card

/-- `P(I)`: the private variables of `I`, those of `I`-degree exactly `1`. -/
def privates (I : Finset (Fin m)) : Finset (Fin n) :=
  univ.filter fun v => degIn W I v = 1

/-- `∂J`: the variables with a constraint in `J` and a constraint outside `J`. -/
def boundary (J : Finset (Fin m)) : Finset (Fin n) :=
  vars W J ∩ vars W Jᶜ

/-- **Peeling relative to `K`.** `PeelsRel W K J`: the constraint set `J` can be emptied by
repeatedly removing a constraint `j` that has a variable `v ∉ K` lying in no other remaining
constraint. -/
inductive PeelsRel (K : Finset (Fin n)) : Finset (Fin m) → Prop
  /-- The empty set peels. -/
  | empty : PeelsRel K ∅
  /-- Remove `j`, which has the variable `v ∉ K`, private to `j` among the constraints of `J`. -/
  | step {J : Finset (Fin m)} {j : Fin m} {v : Fin n} (hj : j ∈ J) (hv : ∃ r, W j r = v)
      (hvK : v ∉ K) (hpriv : ∀ j' ∈ J, j' ≠ j → ∀ r, W j' r ≠ v) (h : PeelsRel K (J.erase j)) :
      PeelsRel K J

variable {W}

/-- Membership in `P(I)`. -/
theorem mem_privates {I : Finset (Fin m)} {v : Fin n} :
    v ∈ privates W I ↔ degIn W I v = 1 := by
  simp [privates]

/-- `∂(Jᶜ) = ∂J`: the two sides of a cut share their boundary. -/
theorem boundary_compl (J : Finset (Fin m)) : boundary W Jᶜ = boundary W J := by
  rw [boundary, boundary, compl_compl, inter_comm]

/-- `|J| + |Jᶜ| = m`. -/
theorem card_add_card_compl (J : Finset (Fin m)) : J.card + Jᶜ.card = m := by
  rw [card_compl, Fintype.card_fin]
  have := card_le_univ J
  rw [Fintype.card_fin] at this
  omega

/-- `vars` is monotone. -/
theorem vars_mono {I J : Finset (Fin m)} (h : I ⊆ J) : vars W I ⊆ vars W J := by
  intro v hv
  obtain ⟨j, hj, r, hr⟩ := mem_vars.1 hv
  exact mem_vars.2 ⟨j, h hj, r, hr⟩

/-- Peeling relative to `K` gives peeling relative to every `K' ⊆ K`. -/
theorem PeelsRel.mono {K K' : Finset (Fin n)} {J : Finset (Fin m)} (h : PeelsRel W K J)
    (hK : K' ⊆ K) : PeelsRel W K' J := by
  induction h with
  | empty => exact .empty
  | step hj hv hvK hpriv _ ih => exact .step hj hv (fun h => hvK (hK h)) hpriv ih

/-- **Each peeling step consumes a private variable outside `K`**: `|J| ≤ |vars(J) ∖ K|`. -/
theorem PeelsRel.card_le {K : Finset (Fin n)} {J : Finset (Fin m)} (h : PeelsRel W K J) :
    J.card ≤ (vars W J \ K).card := by
  induction h with
  | empty => simp
  | @step J j v hj hv hvK hpriv _ ih =>
    have hsub : vars W (J.erase j) \ K ⊂ vars W J \ K := by
      refine ssubset_iff_of_subset (sdiff_subset_sdiff (vars_mono (erase_subset _ _)) le_rfl)
        |>.2 ⟨v, ?_, ?_⟩
      · obtain ⟨r, hr⟩ := hv
        exact mem_sdiff.2 ⟨mem_vars.2 ⟨j, hj, r, hr⟩, hvK⟩
      · intro h
        obtain ⟨j', hj', r, hr⟩ := mem_vars.1 (mem_sdiff.1 h).1
        exact hpriv j' (mem_of_mem_erase hj') (ne_of_mem_erase hj') r hr
    have := card_lt_card hsub
    rw [← card_erase_add_one hj]
    omega

end Combinatorics

/-! ## (PEEL): the count of extensions -/

section Counting

variable {n m : ℕ} {G : Type*} [Group G]

/-- **Latin property of `x₀ x₁ x₂ = β`.** Each position is determined by the two others. -/
theorem existsUnique_update_mul (z : Fin 3 → G) (r : Fin 3) (β : G) :
    ∃! g, Function.update z r g 0 * Function.update z r g 1 * Function.update z r g 2 = β := by
  fin_cases r
  · refine ⟨β * (z 1 * z 2)⁻¹, by simp [mul_assoc], fun g hg => ?_⟩
    simp at hg
    rw [← hg]; group
  · refine ⟨(z 0)⁻¹ * β * (z 2)⁻¹, by simp [mul_assoc], fun g hg => ?_⟩
    simp at hg
    rw [← hg]; group
  · refine ⟨(z 0 * z 1)⁻¹ * β, by simp [mul_assoc], fun g hg => ?_⟩
    simp at hg
    rw [← hg]; group

variable {W : Fin m → Fin 3 → Fin n} {b : Fin m → G}

/-- A constraint reads only the variables of its scope. -/
theorem sat_update_of_forall_ne {y : Fin n → G} {i : Fin m} {v : Fin n} (g : G)
    (hv : ∀ r, W i r ≠ v) : Sat W b (Function.update y v g) i ↔ Sat W b y i := by
  simp only [Sat, Function.update_of_ne (hv _)]

/-- **One constraint is latin in each variable of its scope** (injective scope): changing only the
variable `v = W(j, r)`, exactly one value satisfies the constraint `j`. -/
theorem existsUnique_sat_update {j : Fin m} (hj : Function.Injective (W j)) {r : Fin 3}
    (y : Fin n → G) : ∃! g, Sat W b (Function.update y (W j r) g) j := by
  have e : ∀ g, (Function.update y (W j r) g ∘ W j) = Function.update (y ∘ W j) r g :=
    fun g => Function.update_comp_eq_of_injective y hj r g
  have key : ∀ g, Sat W b (Function.update y (W j r) g) j ↔
      Function.update (y ∘ W j) r g 0 * Function.update (y ∘ W j) r g 1 *
        Function.update (y ∘ W j) r g 2 = b j := by
    intro g
    rw [← e g]
    rfl
  simp only [key]
  exact existsUnique_update_mul _ r _

variable [DecidableEq G] [Fintype G]

/-- Satisfaction of a constraint is decidable. -/
instance satDecidable (W : Fin m → Fin 3 → Fin n) (b : Fin m → G) (x : Fin n → G) (j : Fin m) :
    Decidable (Sat W b x j) :=
  inferInstanceAs (Decidable (x (W j 0) * x (W j 1) * x (W j 2) = b j))

/-- The extensions of `x` free on `F`: the assignments equal to `x` off `F` that satisfy every
constraint of `J`. With `F = vars(J) ∖ K` these are the solutions of `J` extending `x|_K`. -/
def extensions (W : Fin m → Fin 3 → Fin n) (b : Fin m → G) (J : Finset (Fin m))
    (F : Finset (Fin n)) (x : Fin n → G) : Finset (Fin n → G) :=
  univ.filter fun y => (∀ v ∉ F, y v = x v) ∧ ∀ j ∈ J, Sat W b y j

/-- Membership in the extensions. -/
theorem mem_extensions {J : Finset (Fin m)} {F : Finset (Fin n)} {x y : Fin n → G} :
    y ∈ extensions W b J F x ↔ (∀ v ∉ F, y v = x v) ∧ ∀ j ∈ J, Sat W b y j := by
  simp [extensions]

/-- The peeling step of the count: removing a constraint `j` with a private variable `v ∈ F`
divides the number of extensions by `|G|`. -/
theorem card_extensions_erase {J : Finset (Fin m)} {j : Fin m} {r₀ : Fin 3}
    (hinj : Function.Injective (W j)) (hj : j ∈ J)
    (hpriv : ∀ j' ∈ J, j' ≠ j → ∀ r, W j' r ≠ W j r₀) {F : Finset (Fin n)} (hvF : W j r₀ ∈ F)
    (x : Fin n → G) :
    (extensions W b J F x).card * Fintype.card G = (extensions W b (J.erase j) F x).card := by
  set v := W j r₀ with hv
  set A := extensions W b J F x
  set B := extensions W b (J.erase j) F x
  set C := B.image fun y => Function.update y v 1
  -- the constraints other than `j` do not read `v`
  have hB : ∀ y ∈ B, ∀ g, Function.update y v g ∈ B := by
    intro y hy g
    rw [mem_extensions] at hy ⊢
    refine ⟨fun u hu => ?_, fun i hi => ?_⟩
    · rw [Function.update_of_ne (fun h => hu (by rw [h]; exact hvF))]
      exact hy.1 u hu
    · exact (sat_update_of_forall_ne g (hpriv i (mem_of_mem_erase hi) (ne_of_mem_erase hi))).2
        (hy.2 i hi)
  have hAB : A ⊆ B := by
    intro y hy
    rw [mem_extensions] at hy ⊢
    exact ⟨hy.1, fun i hi => hy.2 i (mem_of_mem_erase hi)⟩
  -- `|B| = |C| · |G|`
  have hBC : B.card = C.card * Fintype.card G := by
    rw [← card_univ, ← card_product]
    refine card_nbij' (fun y => (Function.update y v 1, y v)) (fun p => Function.update p.1 v p.2)
      ?_ ?_ ?_ ?_
    · intro y hy
      simp only [coe_product, coe_univ, Set.mem_prod, Set.mem_univ, and_true, mem_coe]
      exact mem_image_of_mem _ hy
    · rintro ⟨z, g⟩ hz
      simp only [coe_product, coe_univ, Set.mem_prod, Set.mem_univ, and_true, mem_coe] at hz
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
      simp only [mem_coe, Function.update_idem]
      exact hB y hy g
    · intro y _
      simp
    · rintro ⟨z, g⟩ hz
      simp only [coe_product, coe_univ, Set.mem_prod, Set.mem_univ, and_true, mem_coe] at hz
      obtain ⟨y, -, rfl⟩ := mem_image.1 hz
      simp
  -- `|A| = |C|`
  have hAC : A.card = C.card := by
    have himg : A.image (fun y => Function.update y v 1) = C := by
      refine Subset.antisymm (image_subset_image hAB) fun z hz => ?_
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
      obtain ⟨g, hg, -⟩ := existsUnique_sat_update (b := b) hinj (r := r₀) y
      refine mem_image.2 ⟨Function.update y v g, ?_, by simp⟩
      have hy' := hB y hy g
      rw [mem_extensions] at hy' ⊢
      refine ⟨hy'.1, fun i hi => ?_⟩
      by_cases hij : i = j
      · subst hij; exact hg
      · exact hy'.2 i (mem_erase.2 ⟨hij, hi⟩)
    rw [← himg]
    refine (card_image_of_injOn fun y₁ hy₁ y₂ hy₂ h => ?_).symm
    have hne : ∀ u, u ≠ v → y₁ u = y₂ u := fun u hu => by
      simpa [Function.update_of_ne hu] using congrFun h u
    have h₂ : y₂ = Function.update y₁ v (y₂ v) := by
      funext u
      by_cases hu : u = v
      · subst hu; simp
      · rw [Function.update_of_ne hu, hne u hu]
    have hs₁ : Sat W b (Function.update y₁ v (y₁ v)) j := by
      rw [Function.update_eq_self]; exact (mem_extensions.1 hy₁).2 j hj
    have hs₂ : Sat W b (Function.update y₁ v (y₂ v)) j := by
      rw [← h₂]; exact (mem_extensions.1 hy₂).2 j hj
    have hv12 : y₁ v = y₂ v := (existsUnique_sat_update (b := b) hinj (r := r₀) y₁).unique hs₁ hs₂
    rw [h₂, ← hv12, Function.update_eq_self]
  rw [hAC, ← hBC]
/-- **(PEEL), product form.** If every scope of `J` is injective and `J` peels relative to `K`,
then for every `F ⊇ vars(J) ∖ K` and every `x`, `#ext · |G|^{|J|} = |G|^{|F|}`. -/
theorem card_extensions_mul {K : Finset (Fin n)} {J : Finset (Fin m)}
    (hW : ∀ j ∈ J, Function.Injective (W j)) (h : PeelsRel W K J) {F : Finset (Fin n)}
    (hF : vars W J \ K ⊆ F) (x : Fin n → G) :
    (extensions W b J F x).card * Fintype.card G ^ J.card = Fintype.card G ^ F.card := by
  induction h generalizing F x with
  | empty =>
    simp only [card_empty, pow_zero, mul_one]
    have : (univ : Finset (F → G)).card = Fintype.card G ^ F.card := by simp
    rw [← this]
    refine card_nbij' (fun y u => y u) (fun f v => if h : v ∈ F then f ⟨v, h⟩ else x v)
      (fun _ _ => mem_coe.2 (mem_univ _)) (fun f _ => ?_) (fun y hy => ?_) (fun f _ => ?_)
    · rw [mem_coe, mem_extensions]
      exact ⟨fun v hv => by simp [hv], fun j hj => absurd hj (notMem_empty j)⟩
    · funext v
      by_cases hv : v ∈ F
      · simp [hv]
      · simp [hv, (mem_extensions.1 hy).1 v hv]
    · funext u
      simp
  | @step J j v hj hv hvK hpriv _ ih =>
    obtain ⟨r₀, rfl⟩ := hv
    have hvF : W j r₀ ∈ F := hF (mem_sdiff.2 ⟨mem_vars.2 ⟨j, hj, r₀, rfl⟩, hvK⟩)
    have ih' := ih (fun i hi => hW i (mem_of_mem_erase hi))
      ((sdiff_subset_sdiff (vars_mono (erase_subset _ _)) le_rfl).trans hF) x
    rw [← card_extensions_erase (hW j hj) hj hpriv hvF x, ← card_erase_add_one hj, pow_succ] at *
    rw [← ih', mul_assoc, mul_comm (Fintype.card G)]
/-- **(PEEL).** If every scope of `J` is injective and `J` peels relative to `K`, every
assignment `x` has exactly `|G|^{|vars(J) ∖ K| − |J|}` extensions to a solution of `J` (solutions
equal to `x` off `vars(J) ∖ K`, in particular on `K`), for every group `G` and every right-hand
side `b`. -/
theorem card_extensions_eq {K : Finset (Fin n)} {J : Finset (Fin m)}
    (hW : ∀ j ∈ J, Function.Injective (W j)) (h : PeelsRel W K J) (x : Fin n → G) :
    (extensions W b J (vars W J \ K) x).card =
      Fintype.card G ^ ((vars W J \ K).card - J.card) := by
  have e := card_extensions_mul (b := b) hW h subset_rfl x
  rw [← Nat.sub_add_cancel h.card_le, pow_add] at e
  exact Nat.eq_of_mul_eq_mul_right (pow_pos Fintype.card_pos _) e

/-! ## Counting k-wise uniformity of the boundary projection -/

/-- `Sat(J)`: the solutions of `J` on `vars(J)`, each extended by `1` outside `vars(J)`. -/
def solSet (W : Fin m → Fin 3 → Fin n) (b : Fin m → G) (J : Finset (Fin m)) :
    Finset (Fin n → G) :=
  univ.filter fun y => (∀ v ∉ vars W J, y v = 1) ∧ ∀ j ∈ J, Sat W b y j

/-- The fibre of `Sat(J)` over `x|_K`: the solutions of `J` that agree with `x` on `K`. -/
def fibre (W : Fin m → Fin 3 → Fin n) (b : Fin m → G) (J : Finset (Fin m))
    (K : Finset (Fin n)) (x : Fin n → G) : Finset (Fin n → G) :=
  (solSet W b J).filter fun y => ∀ v ∈ K, y v = x v

/-- For `K ⊆ vars(J)`, the fibre over `x|_K` is the set of extensions of `x|_K` (extended by `1`
outside `vars(J)`), free on `vars(J) ∖ K`. -/
theorem fibre_eq_extensions {J : Finset (Fin m)} {K : Finset (Fin n)} (hK : K ⊆ vars W J)
    (x : Fin n → G) :
    fibre W b J K x = extensions W b J (vars W J \ K) (fun v => if v ∈ K then x v else 1) := by
  ext y
  simp only [fibre, solSet, mem_filter, mem_univ, true_and, mem_extensions, mem_sdiff, not_and,
    not_not]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun v hv => ?_, h2⟩
    by_cases hvK : v ∈ K
    · simp [hvK, h3 v hvK]
    · simpa [hvK] using h1 v fun h => hvK (hv h)
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun v hv => ?_, h2⟩, fun v hvK => ?_⟩
    · have hvK : v ∉ K := fun h => hv (hK h)
      simpa [hvK] using h1 v fun h => absurd h hv
    · simpa [hvK] using h1 v fun _ => hvK

/-- **Exact marginal on a peelable `K`.** If `K ⊆ vars(J)` and `J` peels relative to `K`, every
fibre of `Sat(J)` over `G^K` has `|G|^{|vars(J) ∖ K| − |J|}` points. -/
theorem card_fibre {J : Finset (Fin m)} {K : Finset (Fin n)}
    (hW : ∀ j ∈ J, Function.Injective (W j)) (hK : K ⊆ vars W J) (h : PeelsRel W K J)
    (x : Fin n → G) :
    (fibre W b J K x).card = Fintype.card G ^ ((vars W J \ K).card - J.card) := by
  rw [fibre_eq_extensions hK, card_extensions_eq hW h]

/-- The fibre over the empty set is all of `Sat(J)`. -/
theorem fibre_empty (J : Finset (Fin m)) (x : Fin n → G) : fibre W b J ∅ x = solSet W b J := by
  simp [fibre]

/-- **Uniform marginal, counting form.** If `K ⊆ vars(J)` and `J` peels relative to `K`, every
fibre of `Sat(J)` over `G^K` has `|Sat(J)| / |G|^{|K|}` points: the projection of the uniform
measure on `Sat(J)` to `G^K` is uniform. -/
theorem card_fibre_mul_pow {J : Finset (Fin m)} {K : Finset (Fin n)}
    (hW : ∀ j ∈ J, Function.Injective (W j)) (hK : K ⊆ vars W J) (h : PeelsRel W K J)
    (x : Fin n → G) :
    (fibre W b J K x).card * Fintype.card G ^ K.card = (solSet W b J).card := by
  have h0 : PeelsRel W ∅ J := h.mono (empty_subset _)
  rw [← fibre_empty J x, card_fibre hW hK h, card_fibre hW (empty_subset _) h0, sdiff_empty,
    ← pow_add]
  have h1 := h.card_le
  rw [card_sdiff_of_subset hK] at h1 ⊢
  congr 1
  have := card_le_card hK
  omega

/-- **Counting `k`-wise uniformity of the boundary projection.** If every scope of `J` is
injective and `J` peels relative to every `K ⊆ ∂J` with `|K| ≤ k`, then for each such `K` every
`x|_K` has the same number of extensions in `Sat(J)`. -/
theorem boundary_kwise_uniform {J : Finset (Fin m)} {k : ℕ}
    (hW : ∀ j ∈ J, Function.Injective (W j))
    (h : ∀ K ⊆ boundary W J, K.card ≤ k → PeelsRel W K J) {K : Finset (Fin n)}
    (hK : K ⊆ boundary W J) (hk : K.card ≤ k) (x x' : Fin n → G) :
    (fibre W b J K x).card = (fibre W b J K x').card := by
  have hKv : K ⊆ vars W J := hK.trans inter_subset_left
  rw [card_fibre hW hKv (h K hK hk), card_fibre hW hKv (h K hK hk)]

end Counting
/-! ## Stuck sets, (K_peel) and the counting bound -/

section Bound

variable {n m : ℕ} {W : Fin m → Fin 3 → Fin n}

/-- A peelable set has no nonempty subset whose private variables all lie in `K`. -/
theorem PeelsRel.not_subset {K : Finset (Fin n)} {J : Finset (Fin m)} (h : PeelsRel W K J)
    {I : Finset (Fin m)} (hI : I ⊆ J) (hne : I.Nonempty) : ¬ privates W I ⊆ K := by
  induction h generalizing I with
  | empty => exact absurd (subset_empty.1 hI) hne.ne_empty
  | @step J j v hj hv hvK hpriv _ ih =>
    by_cases hjI : j ∈ I
    · intro hsub
      refine hvK (hsub (mem_privates.2 (card_eq_one.2 ⟨j, ?_⟩)))
      ext i
      simp only [mem_filter, mem_singleton]
      refine ⟨fun ⟨hi, r, hr⟩ => ?_, fun hi => hi ▸ ⟨hjI, hv⟩⟩
      by_contra hij
      exact hpriv i (hI hi) hij r hr
    · exact ih (fun i hi => mem_erase.2 ⟨fun h => hjI (h ▸ hi), hI hi⟩) hne

/-- A set none of whose nonempty subsets has all its private variables in `K` peels
relative to `K` (in any order: peeling is greedy). -/
theorem peelsRel_of_forall {K : Finset (Fin n)} {J : Finset (Fin m)}
    (h : ∀ I ⊆ J, I.Nonempty → ¬ privates W I ⊆ K) : PeelsRel W K J := by
  induction J using Finset.strongInduction with
  | H J ih =>
    rcases J.eq_empty_or_nonempty with rfl | hne
    · exact .empty
    obtain ⟨v, hvP, hvK⟩ := not_subset.1 (h J subset_rfl hne)
    obtain ⟨j, hj⟩ := card_eq_one.1 (mem_privates.1 hvP)
    have hjJ : j ∈ J ∧ ∃ r, W j r = v := mem_filter.1 (hj ▸ mem_singleton_self j)
    refine .step hjJ.1 hjJ.2 hvK (fun j' hj' hne' r hr => hne' ?_)
      (ih _ (erase_ssubset hjJ.1) fun I hI => h I (hI.trans (erase_subset _ _)))
    have : j' ∈ J.filter fun j => ∃ r, W j r = v := mem_filter.2 ⟨hj', r, hr⟩
    rwa [hj, mem_singleton] at this

/-- **Peeling is order-independent**: `J` peels relative to `K` iff no nonempty `I ⊆ J` has
`P(I) ⊆ K` (no `K`-stuck subset). -/
theorem peelsRel_iff {K : Finset (Fin n)} {J : Finset (Fin m)} :
    PeelsRel W K J ↔ ∀ I ⊆ J, I.Nonempty → ¬ privates W I ⊆ K :=
  ⟨fun h _ hI hne => h.not_subset hI hne, peelsRel_of_forall⟩

variable (W) in
/-- **`d_S > k`** (one side of (K_peel)): every nonempty `I ⊆ S` whose private variables all lie
in `∂S` has more than `k` private variables. For a side `S ∈ {J, Jᶜ}`, `∂S = ∂J`
(`boundary_compl`). -/
def KPeel (S : Finset (Fin m)) (k : ℕ) : Prop :=
  ∀ I ⊆ S, I.Nonempty → privates W I ⊆ boundary W S → k < (privates W I).card

/-- `d_S > k` iff `S` peels relative to every `K ⊆ ∂S` with `|K| ≤ k`. -/
theorem kPeel_iff {S : Finset (Fin m)} {k : ℕ} :
    KPeel W S k ↔ ∀ K ⊆ boundary W S, K.card ≤ k → PeelsRel W K S := by
  constructor
  · intro h K hK hk
    refine peelsRel_of_forall fun I hI hne hsub => ?_
    have := h I hI hne (hsub.trans hK)
    have := card_le_card hsub
    omega
  · intro h I hI hne hsub
    by_contra hk
    exact (h _ hsub (not_lt.1 hk)).not_subset hI hne subset_rfl

/-- `|vars(J)| + |vars(Jᶜ)| ≤ n + |∂J|`. -/
theorem card_vars_add_card_vars_compl_le (J : Finset (Fin m)) :
    (vars W J).card + (vars W Jᶜ).card ≤ n + (boundary W J).card := by
  rw [← card_union_add_card_inter, boundary]
  have := card_le_univ (vars W J ∪ vars W Jᶜ)
  rw [Fintype.card_fin] at this
  omega

/-- **The counting bound** (two-sided peeling count). If `k ≤ |∂J|` and both `J` and `Jᶜ` peel
relative to every `K ⊆ ∂J` with `|K| ≤ k`, then `n + |∂J| − 2k ≥ m`. -/
theorem counting_bound {J : Finset (Fin m)} {k : ℕ} (hk : k ≤ (boundary W J).card)
    (hJ : ∀ K ⊆ boundary W J, K.card ≤ k → PeelsRel W K J)
    (hJc : ∀ K ⊆ boundary W J, K.card ≤ k → PeelsRel W K Jᶜ) :
    m + 2 * k ≤ n + (boundary W J).card := by
  obtain ⟨K, hKs, hKc⟩ := exists_subset_card_eq hk
  have h1 := (hJ K hKs hKc.le).card_le
  have h2 := (hJc K hKs hKc.le).card_le
  have hK1 : K ⊆ vars W J := hKs.trans inter_subset_left
  have hK2 : K ⊆ vars W Jᶜ := hKs.trans inter_subset_right
  rw [card_sdiff_of_subset hK1] at h1
  rw [card_sdiff_of_subset hK2] at h2
  have h3 := card_le_card hK1
  have h4 := card_le_card hK2
  have h5 := card_vars_add_card_vars_compl_le (W := W) J
  have h6 := card_add_card_compl J
  omega

/-- With all degrees `≥ 2`, a private variable of a side is a boundary variable. -/
theorem privates_subset_boundary (hdeg : ∀ v, 2 ≤ varDegree W v) (S : Finset (Fin m)) :
    privates W S ⊆ boundary W S := by
  intro v hv
  obtain ⟨j, hj⟩ := card_eq_one.1 (mem_privates.1 hv)
  have hjS : j ∈ S ∧ ∃ r, W j r = v := mem_filter.1 (hj ▸ mem_singleton_self j)
  obtain ⟨j', hj', hne⟩ := exists_mem_ne (lt_of_lt_of_le one_lt_two (hdeg v)) j
  obtain ⟨r', hr'⟩ := (mem_filter.1 hj').2
  have hj'S : j' ∉ S := fun h => hne (by
    have : j' ∈ S.filter fun j => ∃ r, W j r = v := mem_filter.2 ⟨h, r', hr'⟩
    rwa [hj, mem_singleton] at this)
  obtain ⟨r, hr⟩ := hjS.2
  exact mem_inter.2 ⟨mem_vars.2 ⟨j, hjS.1, r, hr⟩, mem_vars.2 ⟨j', mem_compl.2 hj'S, r', hr'⟩⟩

/-- With all degrees `≥ 2`, a nonempty side that peels relative to every `K ⊆ ∂S` with
`|K| ≤ k` has `|∂S| > k` (else it would peel relative to `∂S ⊇ P(S)`). -/
theorem lt_card_boundary (hdeg : ∀ v, 2 ≤ varDegree W v) {S : Finset (Fin m)} {k : ℕ}
    (hne : S.Nonempty) (h : ∀ K ⊆ boundary W S, K.card ≤ k → PeelsRel W K S) :
    k < (boundary W S).card := by
  by_contra hk
  exact (h _ subset_rfl (not_lt.1 hk)).not_subset subset_rfl hne
    (privates_subset_boundary hdeg S)

/-- **The counting bound, all degrees `≥ 2`.** Two-sided peeling at `k` on a host with `m ≥ 1`
gives `n + |∂J| − 2k ≥ m`. -/
theorem counting_bound_of_degree (hdeg : ∀ v, 2 ≤ varDegree W v) (hm : 0 < m)
    {J : Finset (Fin m)} {k : ℕ}
    (hJ : ∀ K ⊆ boundary W J, K.card ≤ k → PeelsRel W K J)
    (hJc : ∀ K ⊆ boundary W J, K.card ≤ k → PeelsRel W K Jᶜ) :
    m + 2 * k ≤ n + (boundary W J).card := by
  refine counting_bound ?_ hJ hJc
  rcases J.eq_empty_or_nonempty with rfl | hne
  · have hne : (∅ : Finset (Fin m))ᶜ.Nonempty := ⟨⟨0, hm⟩, by simp⟩
    rw [← boundary_compl] at hJc ⊢
    exact (lt_card_boundary hdeg hne hJc).le
  · exact (lt_card_boundary hdeg hne hJ).le

/-- The degree sum: `∑_v d_v = ∑_j |scope(j)|`. -/
theorem sum_varDegree_eq : ∑ v, varDegree W v = ∑ j, (univ.image (W j)).card := by
  simp only [varDegree, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← card_filter]
  congr 1
  ext v
  simp

/-- `∑_v d_v ≤ 3m`. -/
theorem sum_varDegree_le : ∑ v, varDegree W v ≤ 3 * m := by
  rw [sum_varDegree_eq]
  calc ∑ j, (univ.image (W j)).card ≤ ∑ _j : Fin m, 3 :=
        sum_le_sum fun j _ => (card_image_le).trans (by simp)
    _ = 3 * m := by simp [mul_comm]

/-- With injective scopes, `∑_v d_v = 3m`. -/
theorem sum_varDegree (hW : ∀ j, Function.Injective (W j)) : ∑ v, varDegree W v = 3 * m := by
  rw [sum_varDegree_eq]
  simp [card_image_of_injective _ (hW _), mul_comm]

/-- On a host where every variable has degree `4`, `4n ≤ 3m` (`3m = 4n` with injective
scopes). -/
theorem four_mul_le_of_regular (hdeg : ∀ v, varDegree W v = 4) : 4 * n ≤ 3 * m := by
  have := sum_varDegree_le (W := W)
  simp only [hdeg, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega

/-- **The counting bound on degree-4 hosts.** Two-sided peeling at `k` on a nonempty host where
every variable has degree `4` gives `|∂J| ≥ n/3 + 2k`. -/
theorem counting_bound_regular (hdeg : ∀ v, varDegree W v = 4) (hn : 0 < n)
    {J : Finset (Fin m)} {k : ℕ}
    (hJ : ∀ K ⊆ boundary W J, K.card ≤ k → PeelsRel W K J)
    (hJc : ∀ K ⊆ boundary W J, K.card ≤ k → PeelsRel W K Jᶜ) :
    n + 6 * k ≤ 3 * (boundary W J).card := by
  have h4 := four_mul_le_of_regular hdeg
  have h := counting_bound_of_degree (fun v => (hdeg v).symm ▸ by norm_num) (by omega) hJ hJc
  omega

/-- **The counting bound from (K_peel)**: `d_J > k` and `d_Jᶜ > k` on a nonempty host where every
variable has degree `4` give `|∂J| ≥ n/3 + 2k`. -/
theorem counting_bound_kPeel (hdeg : ∀ v, varDegree W v = 4) (hn : 0 < n)
    {J : Finset (Fin m)} {k : ℕ} (hJ : KPeel W J k) (hJc : KPeel W Jᶜ k) :
    n + 6 * k ≤ 3 * (boundary W J).card := by
  rw [kPeel_iff] at hJ hJc
  rw [boundary_compl] at hJc
  exact counting_bound_regular hdeg hn hJ hJc

end Bound
/-! ## Bilateral uniformity -/

section Bilateral

variable {n m : ℕ} {G : Type*} [Group G] [DecidableEq G] [Fintype G]
  {W : Fin m → Fin 3 → Fin n} {b : Fin m → G}

/-- A side that peels from `∅` has `|Sat(J)| = |G|^{|vars(J)| − |J|}`, in particular `Sat(J)` is
nonempty. -/
theorem card_solSet {J : Finset (Fin m)} (hW : ∀ j ∈ J, Function.Injective (W j))
    (h : PeelsRel W ∅ J) : (solSet W b J).card = Fintype.card G ^ ((vars W J).card - J.card) := by
  rw [← fibre_empty J (1 : Fin n → G), card_fibre hW (empty_subset _) h, sdiff_empty]

/-- **Bilateral (K_peel) gives two `k`-wise uniform boundary projections** (counting form). If all
scopes are injective and `d_J, d_{Jᶜ} > k`, then for every `K ⊆ ∂J` with `|K| ≤ k` and every `x`,
the fibres over `x|_K` of `Sat(J)` and of `Sat(Jᶜ)` have `|Sat(J)| / |G|^{|K|}` and
`|Sat(Jᶜ)| / |G|^{|K|}` points, for every group `G` and every `b`; both `Sat`s are nonempty. -/
theorem bilateral_kwise_uniform (hW : ∀ j, Function.Injective (W j)) {J : Finset (Fin m)}
    {k : ℕ} (hJ : KPeel W J k) (hJc : KPeel W Jᶜ k) {K : Finset (Fin n)}
    (hK : K ⊆ boundary W J) (hk : K.card ≤ k) (x : Fin n → G) :
    (fibre W b J K x).card * Fintype.card G ^ K.card = (solSet W b J).card ∧
      (fibre W b Jᶜ K x).card * Fintype.card G ^ K.card = (solSet W b Jᶜ).card ∧
      (solSet W b J).Nonempty ∧ (solSet W b Jᶜ).Nonempty := by
  rw [kPeel_iff] at hJ hJc
  rw [boundary_compl] at hJc
  have h1 := hJ K hK hk
  have h2 := hJc K hK hk
  refine ⟨card_fibre_mul_pow (fun j _ => hW j) (hK.trans inter_subset_left) h1 x,
    card_fibre_mul_pow (fun j _ => hW j) (hK.trans inter_subset_right) h2 x, ?_, ?_⟩
  · rw [← card_pos, card_solSet (fun j _ => hW j) (h1.mono (empty_subset _))]
    exact pow_pos Fintype.card_pos _
  · rw [← card_pos, card_solSet (fun j _ => hW j) (h2.mono (empty_subset _))]
    exact pow_pos Fintype.card_pos _

end Bilateral

/-! ## Closing costs in the universal cover and Lemma 1 -/

section Cover

variable {n m : ℕ} (W : Fin m → Fin 3 → Fin n) (S : Finset (Fin m))

/-- `s(v, j') = ∑_{u ∈ j', u ≠ v} x(u, j')`, summed over the positions of `j'` that do not hold
`v`. -/
def sideSum (x : Fin n → Fin m → ℕ∞) (v : Fin n) (j' : Fin m) : ℕ∞ :=
  ∑ r ∈ univ.filter (fun r => W j' r ≠ v), x (W j' r) j'

/-- The closing operator of the side `S`: `1` at a boundary variable, and at a free variable `v`
the least `s(v, j')` over the other constraints `j' ∋ v` of `S`. -/
noncomputable def closeOp : (Fin n → Fin m → ℕ∞) →o (Fin n → Fin m → ℕ∞) where
  toFun x v j := if v ∈ boundary W S then 1 else
    ⨅ j' ∈ S.filter (fun j' => j' ≠ j ∧ ∃ r, W j' r = v), sideSum W x v j'
  monotone' x y hxy v j := by
    dsimp only
    split_ifs
    · exact le_rfl
    · exact iInf₂_mono fun j' _ => sum_le_sum fun r _ => hxy _ _

/-- **The closing costs `c(v, j)`** of the side `S`: the greatest fixed point of the closing
operator, i.e. the least cost of a finite closing tree in the universal cover (`⊤` if none). -/
noncomputable def closeCost : Fin n → Fin m → ℕ∞ :=
  OrderHom.gfp (closeOp W S)

/-- `cost(j) = ∑_{v ∈ j} c(v, j)`, summed over the three positions of `j`. -/
noncomputable def cost (j : Fin m) : ℕ∞ :=
  ∑ r, closeCost W S (W j r) j

/-- `L_S = min_{j ∈ S} cost(j)`. -/
noncomputable def Lside : ℕ∞ :=
  ⨅ j ∈ S, cost W S j

/-- **Closing trees.** `Closes W S v j I P c`: a finite closing tree of the incidence `(v, j)`
in the universal cover of the incidence graph, using the host constraints `I`, with boundary
leaves `P` and cost `c`. A leaf is a boundary variable (cost `1`); a free variable `v` is closed
through another constraint `j' ∋ v` of `S` and closing trees of the other variables of `j'`. -/
inductive Closes : Fin n → Fin m → Finset (Fin m) → Finset (Fin n) → ℕ → Prop
  /-- A boundary variable closes at cost `1`. -/
  | leaf {v : Fin n} {j : Fin m} (hv : v ∈ boundary W S) : Closes v j ∅ {v} 1
  /-- A free variable closes through another constraint `j'` of `S` containing it. -/
  | node {v : Fin n} {j j' : Fin m} (I : Fin 3 → Finset (Fin m)) (P : Fin 3 → Finset (Fin n))
      (c : Fin 3 → ℕ) (hv : v ∉ boundary W S) (hj' : j' ∈ S) (hne : j' ≠ j)
      (hvj' : ∃ r, W j' r = v)
      (h : ∀ r, W j' r ≠ v → Closes (W j' r) j' (I r) (P r) (c r)) :
      Closes v j (insert j' ((univ.filter fun r => W j' r ≠ v).biUnion I))
        ((univ.filter fun r => W j' r ≠ v).biUnion P)
        (∑ r ∈ univ.filter (fun r => W j' r ≠ v), c r)

/-- `u` lies in two distinct constraints of `I`. -/
def Twice (I : Finset (Fin m)) (u : Fin n) : Prop :=
  ∃ j₁ ∈ I, ∃ j₂ ∈ I, j₁ ≠ j₂ ∧ (∃ r, W j₁ r = u) ∧ ∃ r, W j₂ r = u

variable {W S}

/-- `Twice` is monotone. -/
theorem Twice.mono {I I' : Finset (Fin m)} {u : Fin n} (h : Twice W I u) (hI : I ⊆ I') :
    Twice W I' u := by
  obtain ⟨j₁, h₁, j₂, h₂, hne, hu₁, hu₂⟩ := h
  exact ⟨j₁, hI h₁, j₂, hI h₂, hne, hu₁, hu₂⟩

/-- A variable in two constraints of `I` is not private to `I`. -/
theorem not_mem_privates_of_twice {I : Finset (Fin m)} {u : Fin n} (h : Twice W I u) :
    u ∉ privates W I := by
  obtain ⟨j₁, h₁, j₂, h₂, hne, hu₁, hu₂⟩ := h
  rw [mem_privates, degIn]
  have : 1 < (I.filter fun j => ∃ r, W j r = u).card :=
    one_lt_card.2 ⟨j₁, mem_filter.2 ⟨h₁, hu₁⟩, j₂, mem_filter.2 ⟨h₂, hu₂⟩, hne⟩
  omega

/-- A private variable of `I` is a variable of `I`. -/
theorem mem_vars_of_mem_privates {I : Finset (Fin m)} {u : Fin n} (h : u ∈ privates W I) :
    u ∈ vars W I := by
  obtain ⟨j, hj⟩ := card_eq_one.1 (mem_privates.1 h)
  have := mem_filter.1 (hj ▸ mem_singleton_self j)
  obtain ⟨r, hr⟩ := this.2
  exact mem_vars.2 ⟨j, this.1, r, hr⟩

/-- Gluing closing trees under a constraint `j₀` at the positions `R`: every variable of the glued
set is a leaf, lies in two of its constraints, or sits at a position of `j₀` outside `R`. -/
theorem glue {j₀ : Fin m} {R : Finset (Fin 3)} {I : Fin 3 → Finset (Fin m)}
    {P : Fin 3 → Finset (Fin n)}
    (hC : ∀ r ∈ R, W j₀ r ∈ P r ∨ ∃ j' ∈ I r, j' ≠ j₀ ∧ ∃ r', W j' r' = W j₀ r)
    (hD : ∀ r ∈ R, ∀ u ∈ vars W (I r), u ∈ P r ∨ Twice W (I r) u ∨ u = W j₀ r)
    {u : Fin n} (hu : u ∈ vars W (insert j₀ (R.biUnion I))) :
    u ∈ R.biUnion P ∨ Twice W (insert j₀ (R.biUnion I)) u ∨ ∃ r ∉ R, W j₀ r = u := by
  have hsub : ∀ r ∈ R, I r ⊆ insert j₀ (R.biUnion I) := fun r hr =>
    (subset_biUnion_of_mem I hr).trans (subset_insert _ _)
  have pos : ∀ r ∈ R, u = W j₀ r →
      u ∈ R.biUnion P ∨ Twice W (insert j₀ (R.biUnion I)) u := by
    intro r hr hur
    subst hur
    rcases hC r hr with h | ⟨j', hj', hne, r', hr'⟩
    · exact Or.inl (mem_biUnion.2 ⟨r, hr, h⟩)
    · exact Or.inr ⟨j₀, mem_insert_self _ _, j', hsub r hr hj', hne.symm, ⟨r, rfl⟩, r', hr'⟩
  obtain ⟨j'', hj'', r, rfl⟩ := mem_vars.1 hu
  rcases mem_insert.1 hj'' with rfl | hj''
  · by_cases hr : r ∈ R
    · exact (pos r hr rfl).elim Or.inl (Or.inr ∘ Or.inl)
    · exact Or.inr (Or.inr ⟨r, hr, rfl⟩)
  · obtain ⟨r₁, hr₁, hj₁⟩ := mem_biUnion.1 hj''
    rcases hD r₁ hr₁ (W j'' r) (mem_vars.2 ⟨j'', hj₁, r, rfl⟩) with h | h | h
    · exact Or.inl (mem_biUnion.2 ⟨r₁, hr₁, h⟩)
    · exact Or.inr (Or.inl (h.mono (hsub r₁ hr₁)))
    · exact (pos r₁ hr₁ h).elim Or.inl (Or.inr ∘ Or.inl)

/-- The invariants of a closing tree of `(v, j)`: its constraints lie in `S`, its leaves are
boundary variables, at most its cost in number; `v` is a leaf or lies in a constraint of the
tree other than `j`; and every variable of the tree other than `v` is a leaf or lies in two
constraints of the tree. -/
theorem Closes.inv {v : Fin n} {j : Fin m} {I : Finset (Fin m)} {P : Finset (Fin n)} {c : ℕ}
    (hD : Closes W S v j I P c) :
    I ⊆ S ∧ P ⊆ boundary W S ∧ P.card ≤ c ∧
      (v ∈ P ∨ ∃ j' ∈ I, j' ≠ j ∧ ∃ r, W j' r = v) ∧
      ∀ u ∈ vars W I, u ∈ P ∨ Twice W I u ∨ u = v := by
  induction hD with
  | leaf hv =>
    refine ⟨empty_subset _, singleton_subset_iff.2 hv, by simp, Or.inl (mem_singleton_self _),
      fun u hu => ?_⟩
    obtain ⟨j, hj, -⟩ := mem_vars.1 hu
    exact absurd hj (notMem_empty j)
  | @node v j j' I P c hv hj' hne hvj' h ih =>
    set R := univ.filter fun r => W j' r ≠ v
    have hR : ∀ r ∈ R, W j' r ≠ v := fun r hr => (mem_filter.1 hr).2
    refine ⟨?_, ?_, ?_, Or.inr ⟨j', mem_insert_self _ _, hne, hvj'⟩, fun u hu => ?_⟩
    · refine insert_subset hj' (biUnion_subset.2 fun r hr => (ih r (hR r hr)).1)
    · exact biUnion_subset.2 fun r hr => (ih r (hR r hr)).2.1
    · exact (card_biUnion_le).trans (sum_le_sum fun r hr => (ih r (hR r hr)).2.2.1)
    · rcases glue (fun r hr => (ih r (hR r hr)).2.2.2.1) (fun r hr => (ih r (hR r hr)).2.2.2.2)
        hu with h | h | ⟨r, hr, hru⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr ?_)
        rw [← hru]
        by_contra hne'
        exact hr (mem_filter.2 ⟨mem_univ _, hne'⟩)

/-- **Projection of a cover stuck tree.** Closing trees of the three variables of `j ∈ S`, of
total cost `C`, project to a nonempty `I ⊆ S` with `P(I) ⊆ ∂S` and `|P(I)| ≤ C`. -/
theorem exists_stuck_of_closes {j : Fin m} (hj : j ∈ S) {I : Fin 3 → Finset (Fin m)}
    {P : Fin 3 → Finset (Fin n)} {c : Fin 3 → ℕ}
    (h : ∀ r, Closes W S (W j r) j (I r) (P r) (c r)) :
    ∃ I' ⊆ S, I'.Nonempty ∧ privates W I' ⊆ boundary W S ∧ (privates W I').card ≤ ∑ r, c r := by
  refine ⟨insert j (univ.biUnion I), insert_subset hj (biUnion_subset.2 fun r _ => (h r).inv.1),
    insert_nonempty _ _, ?_⟩
  have hP : privates W (insert j (univ.biUnion I)) ⊆ univ.biUnion P := by
    intro u hu
    rcases glue (fun r _ => (h r).inv.2.2.2.1) (fun r _ => (h r).inv.2.2.2.2)
      (mem_vars_of_mem_privates hu) with h' | h' | ⟨r, hr, -⟩
    · exact h'
    · exact absurd hu (not_mem_privates_of_twice h')
    · exact absurd (mem_univ r) hr
  refine ⟨hP.trans (biUnion_subset.2 fun r _ => (h r).inv.2.1), (card_le_card hP).trans ?_⟩
  exact card_biUnion_le.trans (sum_le_sum fun r _ => (h r).inv.2.2.1)
variable (W S) in
/-- The least cost of a closing tree of `(v, j)` (`⊤` if there is none). -/
noncomputable def treeCost (v : Fin n) (j : Fin m) : ℕ∞ :=
  ⨅ (c : ℕ) (_ : ∃ I P, Closes W S v j I P c), (c : ℕ∞)

/-- The least tree cost is attained. -/
theorem exists_closes_of_treeCost_ne_top {v : Fin n} {j : Fin m} (h : treeCost W S v j ≠ ⊤) :
    ∃ I P, Closes W S v j I P (treeCost W S v j).toNat ∧
      treeCost W S v j = ((treeCost W S v j).toNat : ℕ∞) := by
  classical
  have hex : ∃ c, ∃ I P, Closes W S v j I P c := by
    by_contra hne
    exact h (iInf₂_eq_top.2 fun c hc => absurd hc fun h' => hne ⟨c, h'⟩)
  have heq : treeCost W S v j = (Nat.find hex : ℕ∞) := by
    unfold treeCost
    refine le_antisymm (iInf₂_le (Nat.find hex) (Nat.find_spec hex)) (le_iInf₂ fun c hc => ?_)
    exact ENat.natCast_le_natCast.2 (Nat.find_min' hex hc)
  rw [heq, ENat.toNat_natCast]
  exact ⟨(Nat.find_spec hex).choose, (Nat.find_spec hex).choose_spec.choose,
    (Nat.find_spec hex).choose_spec.choose_spec, rfl⟩

/-- Tree costs are a post-fixed point of the closing operator. -/
theorem treeCost_le_closeOp : treeCost W S ≤ closeOp W S (treeCost W S) := by
  classical
  intro v j
  change treeCost W S v j ≤ if v ∈ boundary W S then 1 else _
  split_ifs with hv
  · exact (iInf₂_le 1 ⟨∅, {v}, Closes.leaf hv⟩).trans (by simp)
  refine le_iInf₂ fun j' hj' => ?_
  obtain ⟨hj'S, hne, hvj'⟩ := mem_filter.1 hj'
  set R := univ.filter fun r => W j' r ≠ v
  by_cases htop : ∃ r ∈ R, treeCost W S (W j' r) j' = ⊤
  · have : sideSum W (treeCost W S) v j' = ⊤ := ENat.sum_eq_top.2 htop
    rw [this]
    exact le_top
  push Not at htop
  have hch : ∀ r, ∃ I P, W j' r ≠ v → Closes W S (W j' r) j' I P (treeCost W S (W j' r) j').toNat
      ∧ treeCost W S (W j' r) j' = ((treeCost W S (W j' r) j').toNat : ℕ∞) := by
    intro r
    by_cases hr : W j' r ≠ v
    · obtain ⟨I, P, h1, h2⟩ :=
        exists_closes_of_treeCost_ne_top (htop r (mem_filter.2 ⟨mem_univ _, hr⟩))
      exact ⟨I, P, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨∅, ∅, fun h => absurd h hr⟩
  choose I P hIP using hch
  have hnode := Closes.node (W := W) (S := S) (j := j) I P
    (fun r => (treeCost W S (W j' r) j').toNat) hv hj'S hne hvj' fun r hr => (hIP r hr).1
  refine (iInf₂_le _ ⟨_, _, hnode⟩).trans (le_of_eq ?_)
  rw [sideSum, Nat.cast_sum]
  exact sum_congr rfl fun r hr => ((hIP r (mem_filter.1 hr).2).2).symm

/-- Tree costs bound the closing costs from below: `treeCost ≤ c`. -/
theorem treeCost_le_closeCost : treeCost W S ≤ closeCost W S :=
  OrderHom.le_gfp _ treeCost_le_closeOp

/-- **Lemma 1 (projection), `d_S ≤ L_S`.** If `cost(j) ≤ C` for some `j ∈ S`, there is a
nonempty `I ⊆ S` with `P(I) ⊆ ∂S` and `|P(I)| ≤ C`. -/
theorem exists_stuck_of_cost_le {j : Fin m} (hj : j ∈ S) {C : ℕ} (h : cost W S j ≤ C) :
    ∃ I ⊆ S, I.Nonempty ∧ privates W I ⊆ boundary W S ∧ (privates W I).card ≤ C := by
  have hle : ∑ r, treeCost W S (W j r) j ≤ C :=
    (sum_le_sum fun r _ => treeCost_le_closeCost (W j r) j).trans h
  have hfin : ∀ r, treeCost W S (W j r) j ≠ ⊤ := fun r htop => by
    have : ∑ r, treeCost W S (W j r) j = ⊤ := ENat.sum_eq_top.2 ⟨r, mem_univ _, htop⟩
    rw [this] at hle
    exact ENat.natCast_ne_top C (top_le_iff.1 hle)
  choose I P hIP hc using fun r => exists_closes_of_treeCost_ne_top (hfin r)
  obtain ⟨I', hI'S, hne, hP, hcard⟩ := exists_stuck_of_closes hj hIP
  refine ⟨I', hI'S, hne, hP, hcard.trans ?_⟩
  have : ((∑ r, (treeCost W S (W j r) j).toNat : ℕ) : ℕ∞) ≤ C := by
    rw [Nat.cast_sum]
    exact (le_of_eq (sum_congr rfl fun r _ => (hc r).symm)).trans hle
  exact ENat.natCast_le_natCast.1 this

/-- **Lemma 1, `d_S > k ⇒ L_S > k`.** -/
theorem lt_cost_of_kPeel {k : ℕ} (hS : KPeel W S k) {j : Fin m} (hj : j ∈ S) :
    ((k + 1 : ℕ) : ℕ∞) ≤ cost W S j := by
  by_contra hlt
  rw [not_le, Nat.cast_add, Nat.cast_one, ENat.lt_natCast_add_one_iff] at hlt
  obtain ⟨I, hIS, hne, hP, hcard⟩ := exists_stuck_of_cost_le hj hlt
  exact absurd (hS I hIS hne hP) (not_lt.2 hcard)

/-- **Lemma 1, `d_S ≤ L_S`, as stated on paper**: `d_S > k ⇒ L_S > k`. -/
theorem lt_Lside_of_kPeel {k : ℕ} (hS : KPeel W S k) : ((k + 1 : ℕ) : ℕ∞) ≤ Lside W S :=
  le_iInf₂ fun _ hj => lt_cost_of_kPeel hS hj

end Cover
/-! ## Lemmas 2 and 3: cores, terminals and the per-side count -/

section Charging

/-- Double counting: `∑_{a ∈ s} |{b ∈ t : r a b}| = ∑_{b ∈ t} |{a ∈ s : r a b}|`. -/
theorem sum_card_filter_comm {α β : Type*} (s : Finset α) (t : Finset β) (r : α → β → Prop)
    [∀ a b, Decidable (r a b)] :
    ∑ a ∈ s, (t.filter (r a)).card = ∑ b ∈ t, (s.filter fun a => r a b).card := by
  simp only [card_filter]
  exact sum_comm

/-- In `ℕ∞`: `a + b ≥ 3θ − 2` and `b < θ` give `a ≥ θ` (for `θ ≥ 1`). -/
theorem enat_le_of_le_add {θ : ℕ} (hθ : 1 ≤ θ) {a b : ℕ∞}
    (h : ((3 * θ - 2 : ℕ) : ℕ∞) ≤ a + b) (hb : b < θ) : (θ : ℕ∞) ≤ a := by
  induction a using ENat.recTopCoe with
  | top => exact le_top
  | coe a =>
    induction b using ENat.recTopCoe with
    | top => exact absurd hb (not_lt.2 le_top)
    | coe b =>
      rw [← ENat.natCast_add, ENat.natCast_le_natCast] at h
      rw [ENat.natCast_lt_natCast] at hb
      exact ENat.natCast_le_natCast.2 (by omega)

/-- In `ℕ∞`: `x < θ` gives `x ≤ θ − 1`. -/
theorem enat_le_pred {θ : ℕ} {x : ℕ∞} (h : x < θ) : x ≤ ((θ - 1 : ℕ) : ℕ∞) := by
  induction x using ENat.recTopCoe with
  | top => exact absurd h (not_lt.2 le_top)
  | coe x =>
    rw [ENat.natCast_lt_natCast] at h
    exact ENat.natCast_le_natCast.2 (by omega)

/-- In `ℕ∞`: `a + b ≥ θ` gives `2a ≥ θ` or `2b ≥ θ`. -/
theorem enat_two_mul {θ : ℕ} {a b : ℕ∞} (h : (θ : ℕ∞) ≤ a + b) :
    (θ : ℕ∞) ≤ 2 * a ∨ (θ : ℕ∞) ≤ 2 * b := by
  induction a using ENat.recTopCoe with
  | top => left; simp
  | coe a =>
    induction b using ENat.recTopCoe with
    | top => right; simp
    | coe b =>
      rw [← ENat.natCast_add, ENat.natCast_le_natCast] at h
      have e : ∀ x : ℕ, (2 : ℕ∞) * x = ((2 * x : ℕ) : ℕ∞) := fun x => by push_cast; rfl
      rw [e, e, ENat.natCast_le_natCast, ENat.natCast_le_natCast]
      omega

variable {n m : ℕ} (W : Fin m → Fin 3 → Fin n) (S : Finset (Fin m))

/-- The free variables `F_S` of the side `S`: the variables of `S` off its boundary. -/
def freeVars : Finset (Fin n) := vars W S \ boundary W S

/-- `v` is a **core** at the threshold `θ`: `s(v, j) ≥ θ` at every constraint `j ∋ v`. Free
variables that are not cores are **terminals**. -/
def IsCore (θ : ℕ) (v : Fin n) : Prop :=
  ∀ j, (∃ r, W j r = v) → (θ : ℕ∞) ≤ sideSum W (closeCost W S) v j

/-- Being a core is decidable. -/
noncomputable instance (θ : ℕ) : DecidablePred (IsCore W S θ) := fun v => by
  unfold IsCore; infer_instance

/-- The cores (`κ_S` of them). -/
noncomputable def cores (θ : ℕ) : Finset (Fin n) := (freeVars W S).filter (IsCore W S θ)

/-- The terminals (`τ_S` of them). -/
noncomputable def terminals (θ : ℕ) : Finset (Fin n) :=
  (freeVars W S).filter fun v => ¬ IsCore W S θ v

/-- The terminals of scale `θ` (`τ_{S,θ}` of them): `θ/2 ≤ c(T, j) < θ` at some constraint
`j ∋ T`. For a terminal, `c(T, j) = s₁(T)` at every `j ∋ T` with `c(T, j) < θ`, so this is
the paper's condition `s₁(T) ∈ [⌈θ/2⌉, θ − 1]`. -/
noncomputable def scaleTerminals (θ : ℕ) : Finset (Fin n) :=
  (terminals W S θ).filter fun v =>
    ∃ j, (∃ r, W j r = v) ∧ closeCost W S v j < θ ∧ (θ : ℕ∞) ≤ 2 * closeCost W S v j

/-- `D(j) = {v ∈ j free : c(v, j) ≥ θ}`. -/
noncomputable def Dset (θ : ℕ) (j : Fin m) : Finset (Fin n) :=
  (freeVars W S).filter fun v => (∃ r, W j r = v) ∧ (θ : ℕ∞) ≤ closeCost W S v j

/-- A constraint is **deficient** if it contains a core and `|D(j)| = 1`. -/
def Deficient (θ : ℕ) (j : Fin m) : Prop :=
  (∃ w ∈ cores W S θ, ∃ r, W j r = w) ∧ (Dset W S θ j).card ≤ 1

/-- Being deficient is decidable. -/
noncomputable instance (θ : ℕ) : DecidablePred (Deficient W S θ) := fun j => by
  unfold Deficient; infer_instance

variable {W S}

/-- Membership in `F_S`. -/
theorem mem_freeVars {v : Fin n} : v ∈ freeVars W S ↔ v ∈ vars W S ∧ v ∉ boundary W S := by
  simp [freeVars]

/-- The constraints of a free variable lie in its side. -/
theorem mem_of_mem_freeVars {v : Fin n} {j : Fin m} (hv : v ∈ freeVars W S)
    (hj : ∃ r, W j r = v) : j ∈ S := by
  by_contra hjS
  obtain ⟨r, hr⟩ := hj
  exact (mem_freeVars.1 hv).2
    (mem_inter.2 ⟨(mem_freeVars.1 hv).1, mem_vars.2 ⟨j, mem_compl.2 hjS, r, hr⟩⟩)

/-- The fixed-point equation of the closing costs. -/
theorem closeCost_eq (v : Fin n) (j : Fin m) :
    closeCost W S v j = if v ∈ boundary W S then 1 else
      ⨅ j' ∈ S.filter (fun j' => j' ≠ j ∧ ∃ r, W j' r = v), sideSum W (closeCost W S) v j' := by
  conv_lhs => rw [closeCost, ← OrderHom.map_gfp]
  rfl

/-- A boundary variable has closing cost `1`. -/
theorem closeCost_boundary {v : Fin n} (hv : v ∈ boundary W S) (j : Fin m) :
    closeCost W S v j = 1 := by
  rw [closeCost_eq]
  simp only [hv, ↓reduceIte]

/-- A lower bound on the closing cost of a free variable. -/
theorem le_closeCost {v : Fin n} {j : Fin m} {a : ℕ∞} (hv : v ∉ boundary W S)
    (h : ∀ j' ∈ S, j' ≠ j → (∃ r, W j' r = v) → a ≤ sideSum W (closeCost W S) v j') :
    a ≤ closeCost W S v j := by
  rw [closeCost_eq]
  simp only [hv, ↓reduceIte]
  exact le_iInf₂ fun j' hj' => h j' (mem_filter.1 hj').1 (mem_filter.1 hj').2.1
    (mem_filter.1 hj').2.2

/-- `c(v, j) ≤ s(v, j')` for a free variable `v` and another constraint `j' ∋ v` of `S`. -/
theorem closeCost_le_sideSum {v : Fin n} {j j' : Fin m} (hv : v ∉ boundary W S) (hj' : j' ∈ S)
    (hne : j' ≠ j) (hvj' : ∃ r, W j' r = v) :
    closeCost W S v j ≤ sideSum W (closeCost W S) v j' := by
  rw [closeCost_eq]
  simp only [hv, ↓reduceIte]
  exact iInf₂_le j' (mem_filter.2 ⟨hj', hne, hvj'⟩)

/-- `cost(j) = c(v, j) + s(v, j)` for each variable `v` of `j` (injective scope). -/
theorem cost_eq_add {j : Fin m} (hinj : Function.Injective (W j)) (r₀ : Fin 3) :
    cost W S j = closeCost W S (W j r₀) j + sideSum W (closeCost W S) (W j r₀) j := by
  rw [cost, sideSum, ← add_sum_erase univ _ (mem_univ r₀)]
  congr 1
  refine sum_congr ?_ fun _ _ => rfl
  ext r
  simp [hinj.ne_iff]

variable {θ : ℕ}

/-- **Lemma 2, cores**: a core has `c(v, j) ≥ θ` at each of its constraints. -/
theorem le_closeCost_of_core {v : Fin n} {j : Fin m} (hv : v ∈ cores W S θ) :
    (θ : ℕ∞) ≤ closeCost W S v j :=
  le_closeCost (mem_freeVars.1 (mem_filter.1 hv).1).2 fun j' _ _ hvj' =>
    (mem_filter.1 hv).2 j' hvj'

/-- **Lemma 2, terminals**: if `L_S ≥ 3θ − 2`, a terminal `v` has a unique constraint `j_b ∋ v`
with `c(v, j_b) ≥ θ`; at its other constraints `c(v, j) < θ`. -/
theorem exists_bad_of_terminal (hW : ∀ j, Function.Injective (W j)) (hθ : 1 ≤ θ)
    (hL : ∀ j ∈ S, ((3 * θ - 2 : ℕ) : ℕ∞) ≤ cost W S j) {v : Fin n}
    (hv : v ∈ terminals W S θ) :
    ∃ jb, (∃ r, W jb r = v) ∧ (θ : ℕ∞) ≤ closeCost W S v jb ∧
      ∀ j, (∃ r, W j r = v) → j ≠ jb → closeCost W S v j < θ := by
  obtain ⟨hvF, hnc⟩ := mem_filter.1 hv
  simp only [IsCore, not_forall, not_le] at hnc
  obtain ⟨jb, ⟨r₀, hr₀⟩, hs⟩ := hnc
  have hjb : jb ∈ S := mem_of_mem_freeVars hvF ⟨r₀, hr₀⟩
  have hc := hL jb hjb
  rw [cost_eq_add (hW jb) r₀, hr₀] at hc
  refine ⟨jb, ⟨r₀, hr₀⟩, enat_le_of_le_add hθ hc hs, fun j hj hne => ?_⟩
  exact (closeCost_le_sideSum (mem_freeVars.1 hvF).2 hjb (Ne.symm hne) ⟨r₀, hr₀⟩).trans_lt hs

/-- **Lemma 2 (b)**: if `θ ≥ 3` and `L_S ≥ 3θ − 2`, every constraint of `S` has `|D(j)| ≥ 1`. -/
theorem Dset_nonempty (hθ : 3 ≤ θ) (hL : ∀ j ∈ S, ((3 * θ - 2 : ℕ) : ℕ∞) ≤ cost W S j)
    {j : Fin m} (hj : j ∈ S) : (Dset W S θ j).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hlt : ∀ r, closeCost W S (W j r) j ≤ ((θ - 1 : ℕ) : ℕ∞) := by
    intro r
    by_cases hb : W j r ∈ boundary W S
    · rw [closeCost_boundary hb]
      exact_mod_cast (by omega : 1 ≤ θ - 1)
    · refine enat_le_pred (not_le.1 fun h => ?_)
      have : W j r ∈ Dset W S θ j :=
        mem_filter.2 ⟨mem_freeVars.2 ⟨mem_vars.2 ⟨j, hj, r, rfl⟩, hb⟩, ⟨r, rfl⟩, h⟩
      rw [hne] at this
      exact notMem_empty _ this
  have h1 : cost W S j ≤ ((3 * (θ - 1) : ℕ) : ℕ∞) := by
    refine (sum_le_sum fun r _ => hlt r).trans (le_of_eq ?_)
    simp [mul_comm]
  have h2 := (hL j hj).trans h1
  rw [ENat.natCast_le_natCast] at h2
  omega

/-- **Lemma 2 (d)**: a deficient constraint contains a terminal `T` of scale `θ` at one of its
non-bad constraints (`c(T, j) < θ`). -/
theorem exists_scale_of_deficient (hW : ∀ j, Function.Injective (W j)) (hθ : 3 ≤ θ)
    {j : Fin m} (hj : j ∈ S) (hdef : Deficient W S θ j) :
    ∃ T ∈ scaleTerminals W S θ, (∃ r, W j r = T) ∧ closeCost W S T j < θ := by
  obtain ⟨⟨w, hw, r₀, hr₀⟩, hcard⟩ := hdef
  have hwD : w ∈ Dset W S θ j :=
    mem_filter.2 ⟨(mem_filter.1 hw).1, ⟨r₀, hr₀⟩, le_closeCost_of_core hw⟩
  have hs := (mem_filter.1 hw).2 j ⟨r₀, hr₀⟩
  subst hr₀
  have hR : (univ.filter fun r => W j r ≠ W j r₀) = univ.erase r₀ := by
    ext r; simp [(hW j).ne_iff]
  obtain ⟨r₁, r₂, h12, h⟩ := card_eq_two.1 (by rw [hR, card_erase_of_mem (mem_univ _)]; rfl :
    (univ.filter fun r => W j r ≠ W j r₀).card = 2)
  rw [sideSum, h, sum_pair h12] at hs
  have hmem : ∀ r ∈ ({r₁, r₂} : Finset (Fin 3)), r ≠ r₀ := fun r hr => by
    rw [← h, hR] at hr; exact ne_of_mem_erase hr
  obtain ⟨r, hr, h2⟩ : ∃ r ∈ ({r₁, r₂} : Finset (Fin 3)),
      (θ : ℕ∞) ≤ 2 * closeCost W S (W j r) j := by
    rcases enat_two_mul hs with h' | h'
    · exact ⟨r₁, mem_insert_self _ _, h'⟩
    · exact ⟨r₂, mem_insert_of_mem (mem_singleton_self _), h'⟩
  have hne : W j r ≠ W j r₀ := (hW j).ne (hmem r hr)
  have hb : W j r ∉ boundary W S := fun hb => by
    rw [closeCost_boundary hb, mul_one] at h2
    exact absurd h2 (not_le.2 (by exact_mod_cast (by omega : 2 < θ)))
  have hF : W j r ∈ freeVars W S := mem_freeVars.2 ⟨mem_vars.2 ⟨j, hj, r, rfl⟩, hb⟩
  have hlt : closeCost W S (W j r) j < θ := not_le.1 fun h' =>
    hne (card_le_one.1 hcard _ (mem_filter.2 ⟨hF, ⟨r, rfl⟩, h'⟩) _ hwD)
  have hT : W j r ∈ terminals W S θ := mem_filter.2 ⟨hF, fun hc => absurd
    (le_closeCost_of_core (j := j) (mem_filter.2 ⟨hF, hc⟩)) (not_le.2 hlt)⟩
  exact ⟨W j r, mem_filter.2 ⟨hT, j, ⟨r, rfl⟩, hlt, h2⟩, ⟨r, rfl⟩, hlt⟩
/-- **Lemma 3 (per-side count).** On a host with injective scopes and all degrees `4`, if
`θ ≥ 3` and `L_S ≥ 3θ − 2`, then `|S| ≤ 2|F_S| − τ_S + (3/2) τ_{S,θ}`. -/
theorem lemma3 (hW : ∀ j, Function.Injective (W j)) (hdeg : ∀ v, varDegree W v = 4)
    (hθ : 3 ≤ θ) (hL : ∀ j ∈ S, ((3 * θ - 2 : ℕ) : ℕ∞) ≤ cost W S j) :
    2 * S.card + 2 * (terminals W S θ).card ≤
      4 * (freeVars W S).card + 3 * (scaleTerminals W S θ).card := by
  classical
  -- `R j v`: `v ∈ j` and `c(v, j) ≥ θ`; `Q j T`: `T ∈ j` and `c(T, j) < θ`
  set R : Fin m → Fin n → Prop := fun j v => (∃ r, W j r = v) ∧ (θ : ℕ∞) ≤ closeCost W S v j
  set Q : Fin m → Fin n → Prop := fun j v => (∃ r, W j r = v) ∧ closeCost W S v j < θ
  have hcv : ∀ v, (univ.filter fun j : Fin m => ∃ r, W j r = v).card = 4 := hdeg
  -- per constraint: `2 ≤ |D(j) ∩ cores| + 2 |D(j) ∩ terminals| + [j deficient]`
  have hper : ∀ j ∈ S, 2 ≤ ((cores W S θ).filter (R j)).card +
      2 * ((terminals W S θ).filter (R j)).card + (if Deficient W S θ j then 1 else 0) := by
    intro j hj
    have e1 : (cores W S θ).filter (R j) = (Dset W S θ j).filter (IsCore W S θ) := by
      simp only [cores, Dset, R]; exact filter_comm _ _ _
    have e2 : (terminals W S θ).filter (R j) =
        (Dset W S θ j).filter fun v => ¬ IsCore W S θ v := by
      simp only [terminals, Dset, R]; exact filter_comm _ _ _
    have hsum := card_filter_add_card_filter_not (s := Dset W S θ j) (IsCore W S θ)
    have hpos := (Dset_nonempty hθ hL hj).card_pos
    rw [← e1, ← e2] at hsum
    by_cases hd : Deficient W S θ j
    · simp only [hd, ↓reduceIte]; omega
    · simp only [hd, ↓reduceIte]
      by_contra hlt
      have ha : ((cores W S θ).filter (R j)).card = 1 := by omega
      obtain ⟨w, hw⟩ := card_eq_one.1 ha
      have hw' := mem_filter.1 (hw ▸ mem_singleton_self w)
      exact hd ⟨⟨w, hw'.1, hw'.2.1⟩, by omega⟩
  -- sum over `S`
  have hS : 2 * S.card ≤ ∑ j ∈ S, ((cores W S θ).filter (R j)).card +
      2 * ∑ j ∈ S, ((terminals W S θ).filter (R j)).card +
      ∑ j ∈ S, (if Deficient W S θ j then 1 else 0) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum hper
  -- cores: each lies in at most `4` constraints
  have hcore : ∑ j ∈ S, ((cores W S θ).filter (R j)).card ≤ 4 * (cores W S θ).card := by
    rw [sum_card_filter_comm, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun v _ => ?_
    rw [← hcv v]
    exact card_le_card fun j hj => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).2.1⟩
  -- terminals: each has `c(v, j) ≥ θ` at one constraint only
  have hterm : ∑ j ∈ S, ((terminals W S θ).filter (R j)).card ≤ (terminals W S θ).card := by
    rw [sum_card_filter_comm, card_eq_sum_ones (terminals W S θ)]
    refine sum_le_sum fun v hv => card_le_one.2 fun j₁ h₁ j₂ h₂ => ?_
    obtain ⟨jb, -, -, hjb⟩ := exists_bad_of_terminal hW (by omega) hL hv
    have k : ∀ j ∈ S.filter fun j => R j v, j = jb := fun j h => by
      by_contra hne
      exact absurd (mem_filter.1 h).2.2 (not_le.2 (hjb j (mem_filter.1 h).2.1 hne))
    rw [k j₁ h₁, k j₂ h₂]
  -- deficient constraints: charged to terminals of scale `θ` at their non-bad constraints
  have hdef : ∑ j ∈ S, (if Deficient W S θ j then 1 else 0) ≤
      3 * (scaleTerminals W S θ).card := by
    calc ∑ j ∈ S, (if Deficient W S θ j then 1 else 0)
        ≤ ∑ j ∈ S, ((scaleTerminals W S θ).filter (Q j)).card := by
          refine sum_le_sum fun j hj => ?_
          split_ifs with hd
          · obtain ⟨T, hT, hTj, hlt⟩ := exists_scale_of_deficient hW hθ hj hd
            exact card_pos.2 ⟨T, mem_filter.2 ⟨hT, hTj, hlt⟩⟩
          · exact Nat.zero_le _
      _ = ∑ T ∈ scaleTerminals W S θ, (S.filter fun j => Q j T).card := sum_card_filter_comm _ _ _
      _ ≤ ∑ _T ∈ scaleTerminals W S θ, 3 := by
          refine sum_le_sum fun T hT => ?_
          obtain ⟨jb, hjb, hθjb, -⟩ :=
            exists_bad_of_terminal hW (by omega) hL (mem_filter.1 hT).1
          have hsub : (S.filter fun j => Q j T) ⊆
              (univ.filter fun j : Fin m => ∃ r, W j r = T).erase jb := by
            intro j hj
            refine mem_erase.2 ⟨fun h => ?_, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).2.1⟩⟩
            subst h
            exact absurd (mem_filter.1 hj).2.2 (not_lt.2 hθjb)
          have hjbm : jb ∈ univ.filter fun j : Fin m => ∃ r, W j r = T :=
            mem_filter.2 ⟨mem_univ _, hjb⟩
          refine (card_le_card hsub).trans ?_
          rw [card_erase_of_mem hjbm, hcv T]
      _ = 3 * (scaleTerminals W S θ).card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hF : (cores W S θ).card + (terminals W S θ).card = (freeVars W S).card :=
    card_filter_add_card_filter_not _
  omega
end Charging

/-! ## The two-sided count: what Theorem A's argument gives -/

section TheoremA

variable {n m : ℕ} {W : Fin m → Fin 3 → Fin n}

/-- If every variable lies in a constraint, `|F_J| + |F_{Jᶜ}| + |∂J| = n`. -/
theorem card_freeVars_add_card_freeVars_compl (hcov : ∀ v, ∃ j r, W j r = v)
    (J : Finset (Fin m)) :
    (freeVars W J).card + (freeVars W Jᶜ).card + (boundary W J).card = n := by
  have hu : vars W J ∪ vars W Jᶜ = univ := by
    refine eq_univ_of_forall fun v => ?_
    obtain ⟨j, r, hr⟩ := hcov v
    by_cases hj : j ∈ J
    · exact mem_union_left _ (mem_vars.2 ⟨j, hj, r, hr⟩)
    · exact mem_union_right _ (mem_vars.2 ⟨j, mem_compl.2 hj, r, hr⟩)
  have h1 : n + (boundary W J).card = (vars W J).card + (vars W Jᶜ).card := by
    have := card_union_add_card_inter (vars W J) (vars W Jᶜ)
    rw [hu, card_univ, Fintype.card_fin] at this
    exact this
  have h2 : (freeVars W J).card = (vars W J).card - (boundary W J).card :=
    card_sdiff_of_subset inter_subset_left
  have h3 : (freeVars W Jᶜ).card = (vars W Jᶜ).card - (boundary W J).card := by
    rw [freeVars, boundary_compl]; exact card_sdiff_of_subset inter_subset_right
  have h4 : (boundary W J).card ≤ (vars W J).card := card_le_card inter_subset_left
  have h5 : (boundary W J).card ≤ (vars W Jᶜ).card := card_le_card inter_subset_right
  omega

/-- **The two-sided count of Theorem A, as it follows from Lemma 3.** On a host with
injective scopes and all degrees `4`, if `θ ≥ 3` and `L_J, L_{Jᶜ} ≥ 3θ − 2`, then
`12|∂J| + 6τ ≤ 4n + 9τ_θ`, where `τ = τ_J + τ_{Jᶜ}` counts the terminals and
`τ_θ = τ_{J,θ} + τ_{Jᶜ,θ}` the terminals of scale `θ` (both at the threshold `θ`). That is,
`|∂J| ≤ n/3 − τ/2 + 3τ_θ/4`. -/
theorem boundary_bound (hW : ∀ j, Function.Injective (W j)) (hdeg : ∀ v, varDegree W v = 4)
    {θ : ℕ} (hθ : 3 ≤ θ) {J : Finset (Fin m)} (hLJ : ((3 * θ - 2 : ℕ) : ℕ∞) ≤ Lside W J)
    (hLJc : ((3 * θ - 2 : ℕ) : ℕ∞) ≤ Lside W Jᶜ) :
    12 * (boundary W J).card + 6 * ((terminals W J θ).card + (terminals W Jᶜ θ).card) ≤
      4 * n + 9 * ((scaleTerminals W J θ).card + (scaleTerminals W Jᶜ θ).card) := by
  have h1 := lemma3 hW hdeg hθ (le_iInf₂_iff.1 hLJ)
  have h2 := lemma3 hW hdeg hθ (le_iInf₂_iff.1 hLJc)
  have hcov : ∀ v, ∃ j r, W j r = v := fun v => by
    have : 0 < varDegree W v := by rw [hdeg v]; norm_num
    obtain ⟨j, hj⟩ := card_pos.1 this
    exact ⟨j, (mem_filter.1 hj).2⟩
  have h3 := card_freeVars_add_card_freeVars_compl hcov J
  have h4 := card_add_card_compl J
  have h5 : 3 * m = 4 * n := by
    rw [← sum_varDegree hW]
    simp [hdeg, mul_comm]
  omega

/-- **Theorem A under the scale condition.** With the hypotheses of `boundary_bound`, if
`3τ_θ ≤ 2τ` (the step of the paper's proof that is not justified in general), then `|∂J| ≤ n/3`. -/
theorem three_mul_boundary_le_of_scale (hW : ∀ j, Function.Injective (W j))
    (hdeg : ∀ v, varDegree W v = 4) {θ : ℕ} (hθ : 3 ≤ θ) {J : Finset (Fin m)}
    (hLJ : ((3 * θ - 2 : ℕ) : ℕ∞) ≤ Lside W J) (hLJc : ((3 * θ - 2 : ℕ) : ℕ∞) ≤ Lside W Jᶜ)
    (hscale : 3 * ((scaleTerminals W J θ).card + (scaleTerminals W Jᶜ θ).card) ≤
      2 * ((terminals W J θ).card + (terminals W Jᶜ θ).card)) :
    3 * (boundary W J).card ≤ n := by
  have := boundary_bound hW hdeg hθ hLJ hLJc
  omega

/-- **The unconditional bound at `θ = 3`.** On a host with injective scopes and all degrees `4`,
`L_J, L_{Jᶜ} ≥ 7` give `|∂J| ≤ n/3 + τ/4`, with `τ` the number of terminals at `θ = 3` (on
paper, the free variables with `s₁ = 2`, since every `s(v, j)` is at least `2`). The bound is
attained by the hosts described in the module docstring. -/
theorem boundary_bound_three (hW : ∀ j, Function.Injective (W j))
    (hdeg : ∀ v, varDegree W v = 4) {J : Finset (Fin m)} (hLJ : (7 : ℕ∞) ≤ Lside W J)
    (hLJc : (7 : ℕ∞) ≤ Lside W Jᶜ) :
    12 * (boundary W J).card ≤ 4 * n + 3 * ((terminals W J 3).card + (terminals W Jᶜ 3).card) := by
  have := boundary_bound hW hdeg le_rfl (θ := 3) (J := J) hLJ hLJc
  have h1 : (scaleTerminals W J 3).card ≤ (terminals W J 3).card :=
    card_le_card (filter_subset _ _)
  have h2 : (scaleTerminals W Jᶜ 3).card ≤ (terminals W Jᶜ 3).card :=
    card_le_card (filter_subset _ _)
  omega

/-- **What Corollary A's argument gives.** On a nonempty host with injective scopes and all degrees
`4`, a cut with `d_J, d_{Jᶜ} ≥ 13` (bilateral (K_peel) at `k = 12`) has
`6τ + 288 ≤ 9τ₅` (terminals at the threshold `5`, `τ₅` of scale `5`): Lemma 1 gives
`L_J, L_{Jᶜ} ≥ 13`, the counting bound gives `|∂J| ≥ n/3 + 24`. -/
theorem corollaryA_count (hW : ∀ j, Function.Injective (W j)) (hdeg : ∀ v, varDegree W v = 4)
    (hn : 0 < n) {J : Finset (Fin m)} (hJ : KPeel W J 12) (hJc : KPeel W Jᶜ 12) :
    6 * ((terminals W J 5).card + (terminals W Jᶜ 5).card) + 288 ≤
      9 * ((scaleTerminals W J 5).card + (scaleTerminals W Jᶜ 5).card) := by
  have h1 := boundary_bound hW hdeg (θ := 5) (by norm_num) (lt_Lside_of_kPeel hJ)
    (lt_Lside_of_kPeel hJc)
  have h2 := counting_bound_kPeel hdeg hn hJ hJc
  omega

/-- **Corollary A under the scale condition.** If `3τ₅ ≤ 2τ` at the threshold `5`, then
`min(d_J, d_{Jᶜ}) ≤ 12`: bilateral (K_peel) fails at `k = 12`. -/
theorem corollaryA_of_scale (hW : ∀ j, Function.Injective (W j))
    (hdeg : ∀ v, varDegree W v = 4) (hn : 0 < n) {J : Finset (Fin m)}
    (hscale : 3 * ((scaleTerminals W J 5).card + (scaleTerminals W Jᶜ 5).card) ≤
      2 * ((terminals W J 5).card + (terminals W Jᶜ 5).card)) :
    ¬ (KPeel W J 12 ∧ KPeel W Jᶜ 12) := fun ⟨hJ, hJc⟩ => by
  have := corollaryA_count hW hdeg hn hJ hJc
  omega

end TheoremA

end KUniform
