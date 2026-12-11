import Mathlib.Basic.Real.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! # The direct-product lemma: low-degree functions against block phases

Formalises §2 ("direct product without independence of the successes") of the note on the
direct product for inverting the whole word. On `r` disjoint blocks of `B` uniform bits, put
`f_i(x) = ω^{∑_{j ∈ X_i} x_j}`. If `Q_i` has total degree at most `d` and may depend on **all**
the blocks, then for every set `I` of blocks the locus `E_I` where `Q_i = f_i` for every
`i ∈ I` has density at most `p^{|I|}`, with `p = 2^{-B} ∑_{s ≤ min(B, ⌊(B + d)/2⌋)} C(B, s)`.
The proof is the note's: the functions on `E_I` form a space of dimension `|E_I|`, spanned by
the restrictions of the admissible monomials `u_T`, and these are counted. Part G adds the
exponent bookkeeping of the tree gauge of §3, with the planting labelled on the whole ball, and
the leak of the sum in the reading that plants a binary sub-tree only.

Setting.
- `K` is a field and `ω ∈ K` satisfies `ω ≠ 0` and `ω ≠ 1` (the note: `K = F₄`, `ω` of order
  three). The bits form a finite type `α`; a point of the cube is `x : α → Bool`. For the
  lemma itself `α = Fin r × Fin B`, the bit `(i, b)` being bit `b` of block `i`.
- Degree. `bit K x j ∈ {0, 1} ⊆ K` is `x_j`, `mono K T` is the monomial `x_T = ∏_{j ∈ T} x_j`
  as a function on the cube, and `degLE K D` is the span of the `x_T` with `|T| ≤ D` inside
  `(α → Bool) → K`: the functions of degree at most `D` on the cube. `evalCube P` is the
  restriction to the cube of a polynomial `P : MvPolynomial α K`.
- Phases. `u ω x j = 1 + (ω - 1) x_j ∈ {1, ω}` is `u_j`, `uMono ω T = ∏_{j ∈ T} u_j` is `u_T`,
  and `uSpan ω D` is the span of the `u_T` with `|T| ≤ D`. For blocks `X : ι → Finset α` the
  phase of block `i` is `f_i = u_{X_i}`, that is `ω^{∑_{j ∈ X_i} x_j}` (`uMono_eq_pow`).
- Agreement. For `Q : ι → (α → Bool) → K` and `I : Finset ι`, `agreeSet ω X Q I` is
  `E_I = {x | ∀ i ∈ I, Q_i(x) = f_i(x)}`; `admissible X d I` is the set of the `T ⊆ α` with
  `2 |T ∩ X_i| ≤ |X_i| + d` for every `i ∈ I`; `restrict E` is the restriction of functions on
  the cube to a set `E` of points.
- Blocks. `block r B i = {i} × Fin B`; `goodCount B d = N = #{S ⊆ Fin B | 2 |S| ≤ B + d}`;
  `pBound B d = p = 2^{-B} N`; `density E = |E| / 2^{|α|}`.
- Gauge (Part G). A variable of the ball of depth `b` is a `Node`, its path from the centre:
  one step `(c, t)` per level, `c ∈ ℕ` the label of a child constraint (so a variable may have
  any number of child triples, three in the host, four at the centre) and `t` the position
  `0` or `1` of the child in it. Every child triple of a variable with prefix `s` gives its two
  children the prefixes `s0` and `s1`, so a prefix, and a bit, recur on many branches;
  `Node.pre p` is the prefix. The bits are `x : List Bool → ℤ` on the leaves `σ`, `|σ| = b`;
  `subSum x n s = ∑_{σ ⪰ s} x_σ`; `expo b x p = e_w = (-1)^ℓ ∑_{σ ⪰ s} x_σ`; for a group `G`,
  `g ∈ G` and masks `lam, rho : Node → G` (the note's `λ`, `ρ`), `letter g lam rho b x p` is
  the planted letter `z_w = λ_w g^{e_w} ρ_w`.

Main results
1. Degree on the cube (Part A). `mono_mul_mono` : `x_{T₁} x_{T₂} = x_{T₁ ∪ T₂}`;
   **`mul_mem_degLE`** : degrees add under products; `prod_mem_degLE` : a product of `|T|`
   affine functions has degree at most `|T|`; `affine_mem_degLE`; `prod_affine_mem_span`;
   **`degLE_card_eq_top`** : every function on the cube is multilinear;
   **`evalCube_mem_degLE`** : a polynomial of total degree at most `d` restricts to a function
   of degree at most `d`.
2. The coordinates `u_j` (Part B). `u_eq_ite`, `u_ne_zero`, `uMono_eq_pow`;
   `uMono_mem_degLE` : `u_T` has degree at most `|T|`; `u_inv_mem_degLE` : `u_j⁻¹` is affine;
   `mono_mem_span_uMono` : `x_T` is a combination of the `u_S`, `S ⊆ T`;
   **`degLE_le_uSpan`** : the span of the `x_T` with `|T| ≤ D` lies in that of the `u_T` with
   `|T| ≤ D`; `uSpan_card_eq_top`.
3. The dimension argument (Part C). **`uMono_eq_on_agreeSet`** (the replacement step) : on
   `E_I`, for `i ∈ I`, `u_T = u_{T \ X_i} · Q_i · ∏_{j ∈ X_i \ T} u_j⁻¹`;
   **`span_restrict_admissible_eq_top`** : the restrictions of the admissible `u_T` span all
   the functions on `E_I`; `finrank_fun_eq_card` : that space has dimension `|E_I|`;
   **`card_agreeSet_le_card_admissible`** : `|E_I| ≤ #admissible`, for any finite family of
   blocks.
4. The count (Part D). `card_inter_block`, `card_block`; **`card_admissible_block`** : there
   are exactly `2^{(r - |I|) B} N^{|I|}` admissible sets; **`goodCount_eq_sum`** :
   `N = ∑_{s ≤ min(B, ⌊(B + d)/2⌋)} C(B, s)`; `goodCount_le`.
5. The lemma (Part E). **`card_agreeSet_le`** (counting form) :
   `|E_I| ≤ 2^{(r - |I|) B} N^{|I|}`; **`density_agreeSet_le`** (density form) :
   `|E_I| / 2^{rB} ≤ p^{|I|}`; `density_agreeSet_le_of_totalDegree` : the same for
   polynomials `Q_i` of total degree at most `d`; `ne_zero_of_orderOf_eq_three`,
   `ne_one_of_orderOf_eq_three`, `density_agreeSet_le_of_orderOf` (the note's hypothesis);
   `exists_orderOf_eq_three_F4` : `F₄ = GaloisField 2 2` has an element of order three;
   `pBound_le_one`.
6. The finite check (Part F). `exampleQ`, `exampleQ_eq_iff`, `card_agreeSet_exampleQ`;
   **`twoBlocks_max`** : for two blocks of two bits and `d = 1` (`N = 3`), every pair of
   affine functions agrees with `(f_0, f_1)` on at most `9` of the `16` points, and the affine
   pair `exampleQ` reaches `9`; `twoBlocks_max_F4` : the same over `F₄`.
7. The tree gauge (Part G). `subSum_eq_sum`; `expo_centre` : the centre carries the sum of the
   block; `expo_leaf` : a terminal variable carries one signed bit; **`expo_triple`** : every
   internal triple has exponent sum `0`, whatever its label; `expo_triple_perm` (any order);
   `expo_triples_of_nonterminal` : every constraint of a non-terminal variable is internal and
   balanced; `letter_mul_mul`; **`internal_prod_eq`** : at fixed masks with
   `ρ_{a₁} λ_{a₂} = ρ_{a₂} λ_{a₃} = 1`, an internal triple has the constant product
   `λ_{a₁} ρ_{a₃}`; **`letter_leaf_congr`** : a terminal letter depends on one bit;
   **`side_prod_eq_iff`** : for `g` of order three, the product of an unplanted constraint of
   the centre determines `∑ x_σ` modulo `3`.

Comparison with the note
- Field. Only `ω ≠ 0` (to invert `u_j` on `E_I`) and `ω ≠ 1` (so that the `u_T` span the
  functions on the cube) are used; the order three of `ω` and the field `F₄` play no role.
  Both hypotheses are needed: for `ω = 1` every `f_i` is the constant `1`, and for `ω = 0`
  the constant `Q_i = 0` agrees with `f_i` except where block `i` is all zero.
- Degree. `Q_i` is a function on the cube and "degree at most `d`" is membership in the span
  of the multilinear monomials of degree at most `d`; `evalCube_mem_degLE` shows that every
  polynomial of total degree at most `d` qualifies, so the hypothesis is at least as general
  as the note's (and no more: each `x_T` is the restriction of the monomial `∏_{j ∈ T} X_j`;
  that direction is not needed and not stated). Only the `Q_i` with `i ∈ I` need degree at
  most `d`, and each may depend on all the bits.
- Induction. The note lowers the total degree of `u_S` by `2s - B - d > 0`; here the strong
  induction is on `|T|`, and the replacing function `u_{T \ X_i} · Q_i · ∏_{X_i \ T} u_j⁻¹` has
  degree at most `|T \ X_i| + d + |X_i \ T| < |T|` when `2 |T ∩ X_i| > |X_i| + d`. It is then
  rewritten in the `u_S` with `|S|` below `|T|` (`degLE_le_uSpan`), which is the note's
  "multilinearisation preserves the decrease".
- Generality. The dimension bound (`card_agreeSet_le_card_admissible`) holds for any finite
  family of blocks, of any sizes and not necessarily disjoint; disjointness and the common
  size `B` enter only the count. The count is exact: `2^{(r - |I|) B} N^{|I|} = 2^{rB} p^{|I|}`.
- Finite check. The note reports a computation over all pairs of affine polynomials on the four
  bits with coefficients in `F₄`. Here the upper bound `9` is the case `r = B = 2`, `d = 1` of
  the lemma, for every field and every `ω ≠ 0, 1`, and it is reached by
  `Q_i = 1 + (ω - 1)(x_{i,0} + x_{i,1})`, which depends on its own block only and agrees with
  `f_i` except where `x_{i,0} = x_{i,1} = 1`, since `(ω - 1)² ≠ 0`. So the maximum is `9/16`
  over every such field, `F₄` included, without enumeration.
- Gauge. With the planting on the whole ball, the only constraints that are not internal touch
  the ball at its terminal variables, whose letters each depend on one bit, and every
  constraint of the centre is internal, hence constant at fixed masks. In the reading where a
  single child triple is planted per variable (a binary sub-tree), an unplanted constraint of
  the centre has product `l λ_v g^{∑ x_σ} ρ_v r` with `l`, `r` independent of the bits, so one
  read gives `∑ x_σ mod 3` (`side_prod_eq_iff`); the full-ball labelling is needed. The bits
  are integers, not only `0` and `1`, and the triple relations hold in `ℤ`, before reduction
  modulo the order of `g`.

Not formalised
- The asymptotic bound `p ≤ 1/2 + O((d + 1)/√B)` for `d = o(√B)`, which needs an upper bound
  on the central binomial coefficient.
- The rest of the note: the statement of §1; in §3, the existence of masks meeting the triple
  relations, the joint uniformity of the letters, the symbol table at the centre and the
  tree-likeness and separation of the balls in a random host; adaptive reads, the
  approximation of the upper circuit and the moment bound `E (1 + s)^J ≤ (1 + p s)^r` with its
  Chernoff form (§4); and the transfer of §5.

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only.
The hypotheses `ω ≠ 0`, `ω ≠ 1`, the degree bounds on the `Q_i`, the mask relations and the
order of `g` are explicit hypotheses of the theorems; nothing is postulated.
-/

namespace DirectProduct

open Finset Submodule

open scoped Pointwise

/-! ## Part A. Degree on the cube -/

section Degree

variable (K : Type*) [Field K] {α : Type*}

/-- The bit `x_j ∈ {0, 1}` of a point `x` of the cube, as an element of `K`. -/
def bit (x : α → Bool) (j : α) : K := if x j then 1 else 0

/-- The multilinear monomial `x_T = ∏_{j ∈ T} x_j`, as a function on the cube. -/
def mono (T : Finset α) : (α → Bool) → K := fun x => ∏ j ∈ T, bit K x j

/-- The functions of degree at most `D` on the cube: the span of the monomials `x_T` with
`|T| ≤ D`. -/
def degLE (D : ℕ) : Submodule K ((α → Bool) → K) :=
  span K (mono K '' {T | T.card ≤ D})

/-- A product over `T` of functions affine in `φ_j` is a combination of the products
`∏_{j ∈ S} φ_j`, `S ⊆ T`. -/
theorem prod_affine_mem_span [DecidableEq α] (φ : α → (α → Bool) → K) (c₁ c₀ : α → K)
    (T : Finset α) :
    (fun x => ∏ j ∈ T, (c₁ j * φ j x + c₀ j)) ∈
      span K ((fun S : Finset α => fun x => ∏ j ∈ S, φ j x) '' ↑T.powerset) := by
  have h : (fun x => ∏ j ∈ T, (c₁ j * φ j x + c₀ j)) =
      ∑ S ∈ T.powerset, ((∏ j ∈ S, c₁ j) * ∏ j ∈ T \ S, c₀ j) • fun x => ∏ j ∈ S, φ j x := by
    funext x
    rw [Finset.prod_add, Finset.sum_apply]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
    ring
  rw [h]
  exact Submodule.sum_mem _ fun S hS => Submodule.smul_mem _ _ (subset_span ⟨S, hS, rfl⟩)

theorem mono_empty : mono K (∅ : Finset α) = 1 := by
  funext x
  simp [mono]

/-- `x_{T₁} x_{T₂} = x_{T₁ ∪ T₂}`, since `x_j² = x_j` on the cube. -/
theorem mono_mul_mono [DecidableEq α] (T₁ T₂ : Finset α) :
    mono K T₁ * mono K T₂ = mono K (T₁ ∪ T₂) := by
  funext x
  simp only [Pi.mul_apply, mono, bit, Finset.prod_boole, Finset.mem_union, or_imp, forall_and]
  split_ifs <;> simp_all

variable {K}

theorem degLE_mono {D D' : ℕ} (h : D ≤ D') : degLE K (α := α) D ≤ degLE K D' :=
  span_mono (Set.image_mono fun _ hT => le_trans hT h)

theorem mono_mem_degLE {T : Finset α} {D : ℕ} (h : T.card ≤ D) : mono K T ∈ degLE K D :=
  subset_span ⟨T, h, rfl⟩

theorem one_mem_degLE : (1 : (α → Bool) → K) ∈ degLE K 0 := by
  rw [← mono_empty K]
  exact mono_mem_degLE (by simp)

/-- **Products.** Degrees add under multiplication. -/
theorem mul_mem_degLE [DecidableEq α] {f g : (α → Bool) → K} {d₁ d₂ : ℕ}
    (hf : f ∈ degLE K d₁) (hg : g ∈ degLE K d₂) : f * g ∈ degLE K (d₁ + d₂) := by
  have h := Submodule.mul_mem_mul hf hg
  rw [degLE, degLE, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨T₁, hT₁, rfl⟩, _, ⟨T₂, hT₂, rfl⟩, rfl⟩
  exact ⟨T₁ ∪ T₂, (card_union_le _ _).trans (add_le_add hT₁ hT₂), (mono_mul_mono K T₁ T₂).symm⟩

/-- An affine function of one bit has degree at most `1`. -/
theorem affine_mem_degLE [DecidableEq α] (a b : K) (j : α) :
    (fun x => a * bit K x j + b) ∈ degLE K 1 := by
  have h : (fun x => a * bit K x j + b) = a • mono K {j} + b • mono K ∅ := by
    funext x
    simp [mono]
  rw [h]
  exact add_mem (smul_mem _ _ (mono_mem_degLE (by simp)))
    (smul_mem _ _ (mono_mem_degLE (by simp)))

/-- A product of `|T|` functions of degree at most `1` has degree at most `|T|`. -/
theorem prod_mem_degLE [DecidableEq α] (T : Finset α) (g : α → (α → Bool) → K)
    (hg : ∀ j ∈ T, g j ∈ degLE K 1) : ∏ j ∈ T, g j ∈ degLE K T.card := by
  induction T using Finset.induction_on with
  | empty => simpa using one_mem_degLE
  | insert a T ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha, add_comm]
    exact mul_mem_degLE (hg a (mem_insert_self a T))
      (ih fun j hj => hg j (mem_insert_of_mem hj))

/-- The point indicator `δ_y` has degree at most `|α|`. -/
theorem delta_mem_degLE [Fintype α] [DecidableEq α] (y : α → Bool) :
    (fun x => if x = y then (1 : K) else 0) ∈ degLE K (Fintype.card α) := by
  have h : (fun x => if x = y then (1 : K) else 0) = fun x =>
      ∏ j ∈ univ, ((if y j then 1 else -1) * bit K x j + (if y j then 0 else 1)) := by
    funext x
    have hj : ∀ j, ((if y j then 1 else -1) * bit K x j + (if y j then 0 else 1) : K) =
        if x j = y j then 1 else 0 := by
      intro j
      unfold bit
      cases x j <;> cases y j <;> simp
    simp only [hj, prod_boole, mem_univ, true_implies, funext_iff]
  rw [h]
  refine span_mono ?_ (prod_affine_mem_span K (fun j x => bit K x j) _ _ univ)
  rintro _ ⟨S, hS, rfl⟩
  exact ⟨S, (card_le_univ S), rfl⟩

/-- **Every function on the cube is multilinear**: `degLE K |α|` is everything. -/
theorem degLE_card_eq_top [Fintype α] [DecidableEq α] :
    degLE K (α := α) (Fintype.card α) = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  have h : f = ∑ y, f y • (fun x => if x = y then (1 : K) else 0) := by
    funext x
    simp [Finset.sum_apply]
  rw [h]
  exact sum_mem fun y _ => smul_mem _ _ (delta_mem_degLE y)

/-- The restriction to the cube of a polynomial in the bits. -/
noncomputable def evalCube (P : MvPolynomial α K) : (α → Bool) → K :=
  fun x => MvPolynomial.eval (fun j => bit K x j) P

/-- **Every polynomial of total degree at most `d` restricts to a function of degree at most
`d`** on the cube. -/
theorem evalCube_mem_degLE [DecidableEq α] (P : MvPolynomial α K) {d : ℕ}
    (hP : P.totalDegree ≤ d) : evalCube P ∈ degLE K d := by
  have h : evalCube P = ∑ m ∈ P.support, P.coeff m • mono K m.support := by
    funext x
    rw [evalCube, MvPolynomial.eval_eq, Finset.sum_apply]
    refine sum_congr rfl fun m _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, mono]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    have hm : m j ≠ 0 := Finsupp.mem_support_iff.1 hj
    unfold bit
    split_ifs
    · exact one_pow _
    · exact zero_pow hm
  rw [h]
  refine sum_mem fun m hm => smul_mem _ _ (mono_mem_degLE ?_)
  have h1 := MvPolynomial.le_totalDegree hm
  have h2 : m.support.card ≤ m.sum fun _ e => e := by
    rw [Finsupp.sum, card_eq_sum_ones]
    exact sum_le_sum fun j hj => Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hj)
  exact h2.trans (h1.trans hP)

end Degree

/-! ## Part B. The multiplicative coordinates `u_j` -/

section Phase

variable {K : Type*} [Field K] {α : Type*}

/-- The note's `u_j(x) = 1 + (ω - 1) x_j`, which is `1` or `ω`. -/
def u (ω : K) (x : α → Bool) (j : α) : K := 1 + (ω - 1) * bit K x j

theorem u_eq_ite (ω : K) (x : α → Bool) (j : α) : u ω x j = if x j then ω else 1 := by
  unfold u bit
  split_ifs <;> ring

theorem u_ne_zero {ω : K} (hω0 : ω ≠ 0) (x : α → Bool) (j : α) : u ω x j ≠ 0 := by
  rw [u_eq_ite]
  split_ifs
  · exact hω0
  · exact one_ne_zero

/-- The multilinear monomial `u_T = ∏_{j ∈ T} u_j`. The phase of a block `X` is `u_X`. -/
def uMono (ω : K) (T : Finset α) : (α → Bool) → K := fun x => ∏ j ∈ T, u ω x j

/-- `u_T(x) = ω^{∑_{j ∈ T} x_j}`: the note's phase `f_i` is `u_{X_i}`. -/
theorem uMono_eq_pow (ω : K) (T : Finset α) (x : α → Bool) :
    uMono ω T x = ω ^ (T.filter fun j => x j = true).card := by
  simp only [uMono, u_eq_ite, prod_ite, prod_const, one_pow, mul_one]

/-- The span of the `u_T` with `|T| ≤ D`. -/
def uSpan (ω : K) (D : ℕ) : Submodule K ((α → Bool) → K) :=
  span K (uMono ω '' {T | T.card ≤ D})

theorem uMono_eq_prod (ω : K) (T : Finset α) : uMono ω T = ∏ j ∈ T, fun x => u ω x j := by
  funext x
  simp [uMono, Finset.prod_apply]

variable [DecidableEq α]

theorem u_mem_degLE (ω : K) (j : α) : (fun x => u ω x j) ∈ degLE K 1 := by
  have h : (fun x => u ω x j) = fun x => (ω - 1) * bit K x j + 1 := by
    funext x
    unfold u
    ring
  rw [h]
  exact affine_mem_degLE _ _ j

/-- `u_j⁻¹ = 1 + (ω⁻¹ - 1) x_j` is affine on the cube. -/
theorem u_inv_mem_degLE (ω : K) (j : α) : (fun x => (u ω x j)⁻¹) ∈ degLE K 1 := by
  have h : (fun x => (u ω x j)⁻¹) = fun x => (ω⁻¹ - 1) * bit K x j + 1 := by
    funext x
    rw [u_eq_ite]
    unfold bit
    split_ifs <;> simp
  rw [h]
  exact affine_mem_degLE _ _ j

/-- `u_T` has degree at most `|T|`. -/
theorem uMono_mem_degLE (ω : K) (T : Finset α) : uMono ω T ∈ degLE K T.card := by
  rw [uMono_eq_prod]
  exact prod_mem_degLE T _ fun j _ => u_mem_degLE ω j

/-- `x_T` is a combination of the `u_S`, `S ⊆ T`, since `x_j = (u_j - 1) / (ω - 1)`. -/
theorem mono_mem_span_uMono {ω : K} (hω1 : ω ≠ 1) (T : Finset α) :
    mono K T ∈ span K (uMono ω '' (T.powerset : Set (Finset α))) := by
  have hω : ω - 1 ≠ 0 := sub_ne_zero.2 hω1
  have h : mono K T = fun x => ∏ j ∈ T, ((ω - 1)⁻¹ * u ω x j + -(ω - 1)⁻¹) := by
    funext x
    refine prod_congr rfl fun j _ => ?_
    unfold u
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hω, one_mul]
    ring
  rw [h]
  exact prod_affine_mem_span K (fun j x => u ω x j) _ _ T

/-- **Change of basis.** The functions of degree at most `D` lie in the span of the `u_T` with
`|T| ≤ D`. -/
theorem degLE_le_uSpan {ω : K} (hω1 : ω ≠ 1) (D : ℕ) : degLE K (α := α) D ≤ uSpan ω D := by
  refine span_le.2 ?_
  rintro _ ⟨T, hT, rfl⟩
  refine span_mono ?_ (mono_mem_span_uMono hω1 T)
  rintro _ ⟨S, hS, rfl⟩
  exact ⟨S, (card_le_card (mem_powerset.1 hS)).trans hT, rfl⟩

/-- The `u_T` span every function on the cube. -/
theorem uSpan_card_eq_top [Fintype α] {ω : K} (hω1 : ω ≠ 1) :
    uSpan ω (α := α) (Fintype.card α) = ⊤ :=
  eq_top_iff.2 ((degLE_card_eq_top (K := K)).symm.le.trans (degLE_le_uSpan hω1 _))

end Phase

/-! ## Part C. The dimension argument -/

section General

variable {K : Type*} [Field K] {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*}

open scoped Classical in
/-- The agreement set `E_I = {x | Q_i(x) = f_i(x) for every i ∈ I}`, where the phase of the
block `X_i` is `f_i = u_{X_i}`. -/
noncomputable def agreeSet (ω : K) (X : ι → Finset α) (Q : ι → (α → Bool) → K)
    (I : Finset ι) : Finset (α → Bool) :=
  univ.filter fun x => ∀ i ∈ I, Q i x = uMono ω (X i) x

theorem mem_agreeSet {ω : K} {X : ι → Finset α} {Q : ι → (α → Bool) → K} {I : Finset ι}
    {x : α → Bool} : x ∈ agreeSet ω X Q I ↔ ∀ i ∈ I, Q i x = uMono ω (X i) x := by
  classical
  simp [agreeSet]

/-- The admissible sets: `T` meets every block `X_i`, `i ∈ I`, in at most `(|X_i| + d) / 2`
bits. -/
def admissible (X : ι → Finset α) (d : ℕ) (I : Finset ι) : Finset (Finset α) :=
  univ.filter fun T => ∀ i ∈ I, 2 * (T ∩ X i).card ≤ (X i).card + d

/-- The restriction of the functions on the cube to a set `E` of points. -/
def restrict (E : Finset (α → Bool)) : ((α → Bool) → K) →ₗ[K] (E → K) :=
  LinearMap.funLeft K K Subtype.val

omit [Fintype α] [DecidableEq α] in
theorem restrict_apply (E : Finset (α → Bool)) (f : (α → Bool) → K) (x : E) :
    restrict E f x = f x :=
  rfl

omit [Fintype α] [DecidableEq α] in
/-- Every function on `E` is the restriction of a function on the cube. -/
theorem restrict_surjective (E : Finset (α → Bool)) :
    Function.Surjective (restrict (K := K) E) :=
  LinearMap.funLeft_surjective_of_injective K K _ Subtype.val_injective

omit [Fintype α] [DecidableEq α] in
/-- The functions on `E` form a space of dimension `|E|`. -/
theorem finrank_fun_eq_card (E : Finset (α → Bool)) : Module.finrank K (E → K) = E.card := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- **The replacement step.** On `E_I`, for `i ∈ I`,
`u_T = u_{T \ X_i} · Q_i · ∏_{j ∈ X_i \ T} u_j⁻¹`. -/
theorem uMono_eq_on_agreeSet {ω : K} (hω0 : ω ≠ 0) {X : ι → Finset α}
    {Q : ι → (α → Bool) → K} {I : Finset ι} {x : α → Bool} (hx : x ∈ agreeSet ω X Q I)
    {i : ι} (hi : i ∈ I) (T : Finset α) :
    uMono ω T x =
      (uMono ω (T \ X i) * Q i * ∏ j ∈ X i \ T, fun y => (u ω y j)⁻¹) x := by
  have hQ := mem_agreeSet.1 hx i hi
  have hR : ∏ j ∈ X i \ T, u ω x j ≠ 0 := prod_ne_zero_iff.2 fun j _ => u_ne_zero hω0 x j
  simp only [Pi.mul_apply, Finset.prod_apply, hQ, uMono]
  rw [← prod_inter_mul_prod_sdiff T (X i), ← prod_inter_mul_prod_sdiff (X i) T, inter_comm,
    prod_inv_distrib]
  rw [mul_comm (∏ j ∈ X i ∩ T, u ω x j), mul_assoc, mul_assoc, mul_inv_cancel₀ hR, mul_one]

/-- **Spanning.** If every `Q_i` with `i ∈ I` has degree at most `d`, the restrictions to `E_I`
of the admissible `u_T` span all the functions on `E_I`. -/
theorem span_restrict_admissible_eq_top {ω : K} (hω0 : ω ≠ 0) (hω1 : ω ≠ 1)
    (X : ι → Finset α) (Q : ι → (α → Bool) → K) (I : Finset ι) {d : ℕ}
    (hQ : ∀ i ∈ I, Q i ∈ degLE K d) :
    span K ((fun T => restrict (agreeSet ω X Q I) (uMono ω T)) ''
      (admissible X d I : Set (Finset α))) = ⊤ := by
  set E := agreeSet ω X Q I
  set W := span K ((fun T => restrict E (uMono ω T)) '' (admissible X d I : Set (Finset α)))
  have key : ∀ n, ∀ T : Finset α, T.card = n → restrict E (uMono ω T) ∈ W := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro T hTn
      by_cases hT : ∀ i ∈ I, 2 * (T ∩ X i).card ≤ (X i).card + d
      · exact subset_span ⟨T, mem_coe.2 (mem_filter.2 ⟨mem_univ _, hT⟩), rfl⟩
      · push Not at hT
        obtain ⟨i, hi, hlt⟩ := hT
        have hg : uMono ω (T \ X i) * Q i * (∏ j ∈ X i \ T, fun y => (u ω y j)⁻¹) ∈
            degLE K ((T \ X i).card + d + (X i \ T).card) :=
          mul_mem_degLE (mul_mem_degLE (uMono_mem_degLE ω _) (hQ i hi))
            (prod_mem_degLE _ _ fun j _ => u_inv_mem_degLE ω j)
        have hlt' : (T \ X i).card + d + (X i \ T).card < n := by
          have h1 := card_inter_add_card_sdiff T (X i)
          have h2 := card_inter_add_card_sdiff (X i) T
          rw [inter_comm] at h2
          omega
        have hres : restrict E (uMono ω T) =
            restrict E (uMono ω (T \ X i) * Q i * ∏ j ∈ X i \ T, fun y => (u ω y j)⁻¹) := by
          funext x
          exact uMono_eq_on_agreeSet hω0 x.2 hi T
        rw [hres]
        have hmap : map (restrict E) (uSpan ω ((T \ X i).card + d + (X i \ T).card)) ≤ W := by
          rw [uSpan, map_span, span_le]
          rintro _ ⟨_, ⟨S, hS, rfl⟩, rfl⟩
          exact ih _ (lt_of_le_of_lt hS hlt') S rfl
        exact hmap (mem_map_of_mem (degLE_le_uSpan hω1 _ hg))
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨f, rfl⟩ := restrict_surjective E g
  have hf : f ∈ uSpan ω (Fintype.card α) := by
    rw [uSpan_card_eq_top hω1]
    trivial
  have hmap : map (restrict E) (uSpan ω (Fintype.card α)) ≤ W := by
    rw [uSpan, map_span, span_le]
    rintro _ ⟨_, ⟨S, _, rfl⟩, rfl⟩
    exact key _ S rfl
  exact hmap (mem_map_of_mem hf)

/-- **Dimension bound.** For any finite family of blocks `X_i`, if every `Q_i` with `i ∈ I` has
degree at most `d`, then `|E_I|` is at most the number of admissible sets. -/
theorem card_agreeSet_le_card_admissible {ω : K} (hω0 : ω ≠ 0) (hω1 : ω ≠ 1)
    (X : ι → Finset α) (Q : ι → (α → Bool) → K) (I : Finset ι) {d : ℕ}
    (hQ : ∀ i ∈ I, Q i ∈ degLE K d) :
    (agreeSet ω X Q I).card ≤ (admissible X d I).card := by
  classical
  set E := agreeSet ω X Q I
  have h := finrank_span_finset_le_card (R := K)
    ((admissible X d I).image fun T => restrict E (uMono ω T))
  rw [Set.finrank, coe_image, span_restrict_admissible_eq_top hω0 hω1 X Q I hQ, finrank_top,
    finrank_fun_eq_card] at h
  exact h.trans card_image_le

end General

/-! ## Part D. Blocks of `B` bits and the count of admissible sets -/

section Blocks

variable {r B : ℕ}

/-- The block `X_i = {i} × Fin B` of the bits `Fin r × Fin B`. -/
def block (r B : ℕ) (i : Fin r) : Finset (Fin r × Fin B) := univ.filter fun p => p.1 = i

/-- The note's `N = #{S ⊆ Fin B | 2 |S| ≤ B + d}`, so that `p = 2^{-B} N`. -/
def goodCount (B d : ℕ) : ℕ := (univ.filter fun S : Finset (Fin B) => 2 * S.card ≤ B + d).card

/-- The slice `{b | (i, b) ∈ T}` of a set of bits at block `i`. -/
def slice (T : Finset (Fin r × Fin B)) (i : Fin r) : Finset (Fin B) :=
  univ.filter fun b => (i, b) ∈ T

theorem card_inter_block (T : Finset (Fin r × Fin B)) (i : Fin r) :
    (T ∩ block r B i).card = (slice T i).card := by
  refine card_nbij' (fun p => p.2) (fun b => (i, b)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [coe_inter, Set.mem_inter_iff, mem_coe, block, slice, mem_filter, mem_univ,
      true_and] at hp ⊢
    rw [← hp.2]
    exact hp.1
  · intro b hb
    simpa [block, slice] using hb
  · rintro ⟨a, b⟩ hp
    simp only [coe_inter, Set.mem_inter_iff, mem_coe, block, mem_filter, mem_univ,
      true_and] at hp
    simp [hp.2]
  · intro b _
    rfl

theorem card_block (i : Fin r) : (block r B i).card = B := by
  have h := card_inter_block (univ : Finset (Fin r × Fin B)) i
  rw [univ_inter] at h
  rw [h]
  simp [slice]

theorem goodCount_le (B d : ℕ) : goodCount B d ≤ 2 ^ B := by
  calc goodCount B d ≤ (univ : Finset (Finset (Fin B))).card := card_le_univ _
    _ = 2 ^ B := by simp

/-- **The count of admissible sets** (the note's "at most `2^{rB} p^{|I|}` admissible
monomials"): exactly `2^{(r - |I|) B} N^{|I|}`. -/
theorem card_admissible_block (d : ℕ) (I : Finset (Fin r)) :
    (admissible (block r B) d I).card = 2 ^ ((r - I.card) * B) * goodCount B d ^ I.card := by
  classical
  set G : Finset (Finset (Fin B)) := univ.filter fun S => 2 * S.card ≤ B + d
  have hbij : (admissible (block r B) d I).card =
      (Fintype.piFinset fun i => if i ∈ I then G else univ).card := by
    refine card_nbij' (fun T i => slice T i) (fun S => univ.filter fun p => p.2 ∈ S p.1)
      ?_ ?_ ?_ ?_
    · intro T hT
      simp only [admissible, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, card_block,
        card_inter_block] at hT
      simp only [Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, mem_coe, true_implies]
      intro i
      split_ifs with hi
      · exact mem_filter.2 ⟨mem_univ _, hT i hi⟩
      · exact mem_univ _
    · intro S hS
      simp only [Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, mem_coe, true_implies] at hS
      simp only [admissible, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, card_block,
        card_inter_block]
      intro i hi
      have h := hS i
      simp only [hi, ↓reduceIte] at h
      have hsl : slice (univ.filter fun p : Fin r × Fin B => p.2 ∈ S p.1) i = S i := by
        ext b
        simp [slice]
      rw [hsl]
      exact (mem_filter.1 h).2
    · intro T _
      ext ⟨a, b⟩
      simp [slice]
    · intro S _
      funext i
      ext b
      simp [slice]
  rw [hbij, Fintype.card_piFinset]
  simp only [apply_ite card, card_univ, Fintype.card_finset, Fintype.card_fin]
  rw [prod_ite, prod_const, prod_const, filter_univ_mem, pow_mul', mul_comm]
  congr 2
  rw [filter_not, filter_univ_mem, card_sdiff, inter_univ, card_univ, Fintype.card_fin]

/-- `N = ∑_{s ≤ min(B, ⌊(B + d)/2⌋)} C(B, s)`, the note's formula. -/
theorem goodCount_eq_sum (B d : ℕ) :
    goodCount B d = ∑ s ∈ range (min B ((B + d) / 2) + 1), B.choose s := by
  unfold goodCount
  rw [card_eq_sum_card_fiberwise (f := Finset.card) (t := range (min B ((B + d) / 2) + 1))]
  · refine sum_congr rfl fun s hs => ?_
    have hs' : s ≤ (B + d) / 2 := Nat.le_of_lt_succ ((mem_range.1 hs).trans_le
      (Nat.succ_le_succ (min_le_right _ _)))
    have h : ((univ.filter fun S : Finset (Fin B) => 2 * S.card ≤ B + d).filter
        fun S => S.card = s) = powersetCard s univ := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        omega
    rw [h, card_powersetCard, card_univ, Fintype.card_fin]
  · intro S hS
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, coe_range,
      Set.mem_Iio] at hS ⊢
    have h1 : S.card ≤ B := by simpa using card_le_univ S
    exact Nat.lt_succ_of_le (le_min h1 (by omega))

end Blocks

/-! ## Part E. The direct-product lemma -/

section Main

variable {K : Type*} [Field K] {r B d : ℕ}

/-- **The direct-product lemma, counting form.** On `r` blocks of `B` bits, if `Q_i` has
degree at most `d` for every `i ∈ I` (and may depend on all the blocks), then the set `E_I`
where `Q_i = f_i` for every `i ∈ I` has at most `2^{(r - |I|) B} N^{|I|}` points. -/
theorem card_agreeSet_le {ω : K} (hω0 : ω ≠ 0) (hω1 : ω ≠ 1)
    (Q : Fin r → (Fin r × Fin B → Bool) → K) (I : Finset (Fin r))
    (hQ : ∀ i ∈ I, Q i ∈ degLE K d) :
    (agreeSet ω (block r B) Q I).card ≤ 2 ^ ((r - I.card) * B) * goodCount B d ^ I.card :=
  (card_agreeSet_le_card_admissible hω0 hω1 _ Q I hQ).trans (card_admissible_block d I).le

/-- The note's `p = 2^{-B} N`. -/
noncomputable def pBound (B d : ℕ) : ℝ := (goodCount B d : ℝ) / 2 ^ B

/-- The density `|E| / 2^{|α|}` of a set of points of the cube. -/
noncomputable def density {α : Type*} [Fintype α] [DecidableEq α] (E : Finset (α → Bool)) :
    ℝ :=
  (E.card : ℝ) / Fintype.card (α → Bool)

theorem card_cube : Fintype.card (Fin r × Fin B → Bool) = 2 ^ (r * B) := by
  simp

theorem pBound_le_one (B d : ℕ) : pBound B d ≤ 1 := by
  unfold pBound
  rw [div_le_one (by positivity)]
  exact_mod_cast goodCount_le B d

/-- **The direct-product lemma, density form.** `E_I` has density at most `p^{|I|}`. -/
theorem density_agreeSet_le {ω : K} (hω0 : ω ≠ 0) (hω1 : ω ≠ 1)
    (Q : Fin r → (Fin r × Fin B → Bool) → K) (I : Finset (Fin r))
    (hQ : ∀ i ∈ I, Q i ∈ degLE K d) :
    density (agreeSet ω (block r B) Q I) ≤ pBound B d ^ I.card := by
  have h := card_agreeSet_le hω0 hω1 Q I hQ
  have hI : I.card ≤ r := by simpa using card_le_univ I
  have h' : ((agreeSet ω (block r B) Q I).card : ℝ) ≤
      2 ^ ((r - I.card) * B) * (goodCount B d : ℝ) ^ I.card := by
    exact_mod_cast h
  have hr : r * B = (r - I.card) * B + B * I.card := by
    rw [mul_comm B, ← add_mul, Nat.sub_add_cancel hI]
  unfold density pBound
  rw [card_cube, div_pow, ← pow_mul, hr, Nat.cast_pow, Nat.cast_ofNat, pow_add,
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc ((agreeSet ω (block r B) Q I).card : ℝ) * 2 ^ (B * I.card)
      ≤ 2 ^ ((r - I.card) * B) * (goodCount B d : ℝ) ^ I.card * 2 ^ (B * I.card) := by gcongr
    _ = (goodCount B d : ℝ) ^ I.card * (2 ^ ((r - I.card) * B) * 2 ^ (B * I.card)) := by ring

/-- **The lemma for polynomials.** The density form, for polynomials `Q_i` in the `rB` bits of
total degree at most `d`. -/
theorem density_agreeSet_le_of_totalDegree {ω : K} (hω0 : ω ≠ 0) (hω1 : ω ≠ 1)
    (P : Fin r → MvPolynomial (Fin r × Fin B) K) (I : Finset (Fin r))
    (hP : ∀ i ∈ I, (P i).totalDegree ≤ d) :
    density (agreeSet ω (block r B) (fun i => evalCube (P i)) I) ≤ pBound B d ^ I.card :=
  density_agreeSet_le hω0 hω1 _ I fun i hi => evalCube_mem_degLE (P i) (hP i hi)

/-- An element of order three is not `0`. -/
theorem ne_zero_of_orderOf_eq_three {ω : K} (h : orderOf ω = 3) : ω ≠ 0 := by
  rintro rfl
  have h1 := pow_orderOf_eq_one (0 : K)
  rw [h] at h1
  norm_num at h1

/-- An element of order three is not `1`. -/
theorem ne_one_of_orderOf_eq_three {ω : K} (h : orderOf ω = 3) : ω ≠ 1 := by
  rintro rfl
  rw [orderOf_one] at h
  norm_num at h

/-- **The note's hypothesis**: `ω` of order three. -/
theorem density_agreeSet_le_of_orderOf {ω : K} (hω : orderOf ω = 3)
    (Q : Fin r → (Fin r × Fin B → Bool) → K) (I : Finset (Fin r))
    (hQ : ∀ i ∈ I, Q i ∈ degLE K d) :
    density (agreeSet ω (block r B) Q I) ≤ pBound B d ^ I.card :=
  density_agreeSet_le (ne_zero_of_orderOf_eq_three hω) (ne_one_of_orderOf_eq_three hω) Q I hQ

/-- `F₄ = GaloisField 2 2` has an element of order three, so the note's hypothesis is met. -/
theorem exists_orderOf_eq_three_F4 : ∃ ω : GaloisField 2 2, orderOf ω = 3 := by
  classical
  have := Fintype.ofFinite (GaloisField 2 2)
  have hc : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by norm_num)]
    norm_num
  have hu : Fintype.card (GaloisField 2 2)ˣ = 3 := by
    rw [Fintype.card_units, hc]
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card (G := (GaloisField 2 2)ˣ) 3 (by rw [hu])
  exact ⟨g, by rw [orderOf_units, hg]⟩

end Main

/-! ## Part F. The finite check: two blocks of two bits -/

section Check

variable {K : Type*} [Field K]

/-- The affine pair `Q_i = 1 + (ω - 1)(x_{i,0} + x_{i,1})`, `i = 0, 1`. -/
def exampleQ (ω : K) (i : Fin 2) : (Fin 2 × Fin 2 → Bool) → K :=
  fun x => 1 + (ω - 1) * (bit K x (i, 0) + bit K x (i, 1))

theorem exampleQ_mem_degLE (ω : K) (i : Fin 2) : exampleQ ω i ∈ degLE K 1 := by
  have h : exampleQ ω i =
      (1 : K) • mono K ∅ + (ω - 1) • mono K {(i, 0)} + (ω - 1) • mono K {(i, 1)} := by
    funext x
    simp only [exampleQ, mono, Pi.add_apply, Pi.smul_apply, smul_eq_mul, prod_empty,
      prod_singleton]
    ring
  rw [h]
  exact add_mem (add_mem (smul_mem _ _ (mono_mem_degLE (by simp)))
    (smul_mem _ _ (mono_mem_degLE (by simp)))) (smul_mem _ _ (mono_mem_degLE (by simp)))

theorem block_two (i : Fin 2) : block 2 2 i = {(i, 0), (i, 1)} := by
  ext ⟨a, b⟩
  fin_cases b <;> simp [block, eq_comm]

/-- `Q_i` agrees with `f_i` exactly off the point `x_{i,0} = x_{i,1} = 1` of its block. -/
theorem exampleQ_eq_iff {ω : K} (hω1 : ω ≠ 1) (i : Fin 2) (x : Fin 2 × Fin 2 → Bool) :
    exampleQ ω i x = uMono ω (block 2 2 i) x ↔ ¬(x (i, 0) = true ∧ x (i, 1) = true) := by
  rw [block_two, uMono, prod_pair (by simp)]
  simp only [exampleQ, u_eq_ite, bit]
  cases x (i, 0) <;> cases x (i, 1) <;> simp
  intro h
  apply hω1
  have h2 : (ω - 1) ^ 2 = 0 := by
    rw [← sub_eq_zero] at h
    rw [← neg_eq_zero, ← h]
    ring
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)

theorem card_agreeSet_exampleQ {ω : K} (hω1 : ω ≠ 1) :
    (agreeSet ω (block 2 2) (exampleQ ω) univ).card = 9 := by
  have h : agreeSet ω (block 2 2) (exampleQ ω) univ = univ.filter
      fun x : Fin 2 × Fin 2 → Bool => ∀ i : Fin 2, ¬(x (i, 0) = true ∧ x (i, 1) = true) := by
    ext x
    rw [mem_agreeSet]
    simp [exampleQ_eq_iff hω1]
  rw [h]
  decide

theorem goodCount_two_one : goodCount 2 1 = 3 := by
  decide

/-- **The finite check.** For two blocks of two bits and `d = 1` (`N = 3`), every pair of
affine functions agrees with `(f_0, f_1)` on at most `9` of the `16` points, and the affine
pair `exampleQ` agrees on exactly `9`. -/
theorem twoBlocks_max {ω : K} (hω0 : ω ≠ 0) (hω1 : ω ≠ 1) :
    (∀ Q : Fin 2 → (Fin 2 × Fin 2 → Bool) → K, (∀ i, Q i ∈ degLE K 1) →
      (agreeSet ω (block 2 2) Q univ).card ≤ 9) ∧
    (∀ i, exampleQ ω i ∈ degLE K 1) ∧ (agreeSet ω (block 2 2) (exampleQ ω) univ).card = 9 := by
  refine ⟨fun Q hQ => ?_, exampleQ_mem_degLE ω, card_agreeSet_exampleQ hω1⟩
  have h := card_agreeSet_le hω0 hω1 Q univ fun i _ => hQ i
  rwa [goodCount_two_one, card_univ, Fintype.card_fin] at h

/-- **The finite check over `F₄`**, for `ω` of order three: the maximum is `9/16`. -/
theorem twoBlocks_max_F4 {ω : GaloisField 2 2} (hω : orderOf ω = 3) :
    (∀ Q : Fin 2 → (Fin 2 × Fin 2 → Bool) → GaloisField 2 2, (∀ i, Q i ∈ degLE _ 1) →
      (agreeSet ω (block 2 2) Q univ).card ≤ 9) ∧
    (∀ i, exampleQ ω i ∈ degLE _ 1) ∧ (agreeSet ω (block 2 2) (exampleQ ω) univ).card = 9 :=
  twoBlocks_max (ne_zero_of_orderOf_eq_three hω) (ne_one_of_orderOf_eq_three hω)

end Check

/-! ## Part G. The tree gauge of §3 with the full-ball labelling -/

section Gauge

/-- A variable of the ball, given by its path from the centre: one step per level, each step
being the label `c` of a child constraint and the position `t` (`0` or `1`) of the child in it.
Labels are arbitrary, so a node may have any number of child constraints. -/
abbrev Node := List (ℕ × Bool)

/-- The prefix of a node: its child positions, the labels of the constraints forgotten. -/
def Node.pre (p : Node) : List Bool := p.map Prod.snd

/-- `subSum x n s` is `∑_{σ ⪰ s} x_σ` over the `2^n` leaves `σ = s t`, `|t| = n`, below `s`. -/
def subSum (x : List Bool → ℤ) : ℕ → List Bool → ℤ
  | 0, s => x s
  | n + 1, s => subSum x n (s ++ [false]) + subSum x n (s ++ [true])

/-- The closed form of `subSum`. -/
theorem subSum_eq_sum (x : List Bool → ℤ) (n : ℕ) (s : List Bool) :
    subSum x n s = ∑ t : Fin n → Bool, x (s ++ List.ofFn t) := by
  induction n generalizing s with
  | zero => simp [subSum]
  | succ n ih =>
    rw [subSum, ih, ih, ← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool, add_comm]
    simp [Fin.consEquiv, List.ofFn_succ]

/-- The exponent `e_w = (-1)^ℓ ∑_{σ ⪰ s} x_σ` of the variable `w` at level `ℓ = |p|` and with
prefix `s`, in a ball of depth `b`. -/
def expo (b : ℕ) (x : List Bool → ℤ) (p : Node) : ℤ :=
  (-1) ^ p.length * subSum x (b - p.length) p.pre

/-- The centre carries the sum of the block. -/
theorem expo_centre (b : ℕ) (x : List Bool → ℤ) :
    expo b x [] = ∑ σ : Fin b → Bool, x (List.ofFn σ) := by
  simp [expo, Node.pre, subSum_eq_sum]

/-- A terminal variable carries one signed bit. -/
theorem expo_leaf {b : ℕ} (x : List Bool → ℤ) {p : Node} (hp : p.length = b) :
    expo b x p = (-1) ^ b * x p.pre := by
  simp [expo, hp, subSum]

/-- **Every internal triple has exponent sum `0`**, whatever its label `c`. -/
theorem expo_triple {b : ℕ} (x : List Bool → ℤ) {p : Node} (hp : p.length < b) (c : ℕ) :
    expo b x p + expo b x (p ++ [(c, false)]) + expo b x (p ++ [(c, true)]) = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, b - p.length = n + 1 := ⟨b - p.length - 1, by omega⟩
  have hn' : b - (p.length + 1) = n := by omega
  simp only [expo, List.length_append, List.length_singleton, Node.pre, List.map_append,
    List.map_singleton, hn, hn', subSum, pow_succ]
  ring

/-- The same in any order of the three variables. -/
theorem expo_triple_perm {b : ℕ} (x : List Bool → ℤ) {p : Node} (hp : p.length < b) (c : ℕ)
    {a₁ a₂ a₃ : Node} (h : [a₁, a₂, a₃].Perm [p, p ++ [(c, false)], p ++ [(c, true)]]) :
    expo b x a₁ + expo b x a₂ + expo b x a₃ = 0 := by
  have := (h.map (expo b x)).sum_eq
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
  rw [add_assoc, this, ← add_assoc, expo_triple x hp c]

/-- **Every constraint of a non-terminal variable is internal and balanced**: each child
triple `(p, p0, p1)`, whatever its label, and the parent triple of `p = q (c, t)`. -/
theorem expo_triples_of_nonterminal {b : ℕ} (x : List Bool → ℤ) {p : Node}
    (hp : p.length < b) :
    (∀ c, expo b x p + expo b x (p ++ [(c, false)]) + expo b x (p ++ [(c, true)]) = 0) ∧
      ∀ q c t, p = q ++ [(c, t)] →
        expo b x q + expo b x (q ++ [(c, false)]) + expo b x (q ++ [(c, true)]) = 0 := by
  refine ⟨expo_triple x hp, fun q c t hq => expo_triple x ?_ c⟩
  have := congrArg List.length hq
  simp only [List.length_append, List.length_singleton] at this
  omega

variable {G : Type*} [Group G]

/-- The planted letter `z_w = λ_w g^{e_w} ρ_w`. -/
def letter (g : G) (lam rho : Node → G) (b : ℕ) (x : List Bool → ℤ) (p : Node) : G :=
  lam p * g ^ expo b x p * rho p

/-- The product of an ordered triple `(a₁, a₂, a₃)` with `ρ_{a₁} λ_{a₂} = ρ_{a₂} λ_{a₃} = 1` is
`λ_{a₁} g^{e_{a₁} + e_{a₂} + e_{a₃}} ρ_{a₃}`. -/
theorem letter_mul_mul (g : G) (lam rho : Node → G) (b : ℕ) (x : List Bool → ℤ)
    {a₁ a₂ a₃ : Node} (h₁ : rho a₁ * lam a₂ = 1) (h₂ : rho a₂ * lam a₃ = 1) :
    letter g lam rho b x a₁ * letter g lam rho b x a₂ * letter g lam rho b x a₃ =
      lam a₁ * g ^ (expo b x a₁ + expo b x a₂ + expo b x a₃) * rho a₃ := by
  simp only [letter, zpow_add]
  calc lam a₁ * g ^ expo b x a₁ * rho a₁ * (lam a₂ * g ^ expo b x a₂ * rho a₂) *
        (lam a₃ * g ^ expo b x a₃ * rho a₃) =
      lam a₁ * g ^ expo b x a₁ * (rho a₁ * lam a₂) * g ^ expo b x a₂ * (rho a₂ * lam a₃) *
        g ^ expo b x a₃ * rho a₃ := by simp only [mul_assoc]
    _ = _ := by
      rw [h₁, h₂, mul_one, mul_one]
      simp only [mul_assoc]

/-- **Constant product at fixed masks.** An internal triple, in any order compatible with the
masks, has product `λ_{a₁} ρ_{a₃}`, whatever the bits. -/
theorem internal_prod_eq {b : ℕ} (g : G) (lam rho : Node → G) (x : List Bool → ℤ) {p : Node}
    (hp : p.length < b) (c : ℕ) {a₁ a₂ a₃ : Node}
    (h : [a₁, a₂, a₃].Perm [p, p ++ [(c, false)], p ++ [(c, true)]])
    (h₁ : rho a₁ * lam a₂ = 1) (h₂ : rho a₂ * lam a₃ = 1) :
    letter g lam rho b x a₁ * letter g lam rho b x a₂ * letter g lam rho b x a₃ =
      lam a₁ * rho a₃ := by
  rw [letter_mul_mul g lam rho b x h₁ h₂, expo_triple_perm x hp c h, zpow_zero, mul_one]

/-- **A terminal letter depends on one bit.** -/
theorem letter_leaf_congr {b : ℕ} (g : G) (lam rho : Node → G) {x x' : List Bool → ℤ}
    {p : Node} (hp : p.length = b) (hx : x p.pre = x' p.pre) :
    letter g lam rho b x p = letter g lam rho b x' p := by
  simp only [letter, expo_leaf _ hp, hx]

/-- **The binary-sub-tree reading leaks the sum.** If a constraint of the centre is not
planted, its product is `l z_v r`, where `l` and `r` are the products of the letters of the
other two variables on either side of the centre `v` and do not depend on the bits; it
determines `∑ x_σ` modulo `3` when `g` has order three. -/
theorem side_prod_eq_iff {b : ℕ} {g : G} (hg : orderOf g = 3) (lam rho : Node → G)
    (x x' : List Bool → ℤ) (l r : G) :
    l * letter g lam rho b x [] * r = l * letter g lam rho b x' [] * r ↔
      ((∑ σ : Fin b → Bool, x (List.ofFn σ) : ℤ) : ZMod 3) =
        ((∑ σ : Fin b → Bool, x' (List.ofFn σ) : ℤ) : ZMod 3) := by
  rw [mul_left_inj, mul_right_inj, letter, letter, mul_left_inj, mul_right_inj,
    zpow_eq_zpow_iff_modEq, hg, expo_centre, expo_centre, ZMod.intCast_eq_intCast_iff]

end Gauge

end DirectProduct
