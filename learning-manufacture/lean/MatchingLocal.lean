import AffineLocal
import DegreeTwoLocal
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Finite.Perm
import Mathlib.Algebra.Group.Pointwise.Set.Card

/-! # The local lemmas of Lemma 3.2‴: the pair-unit lemma and the class lemma

Context. Lemma 3.2‴ of HOST-MAP §3.2‴ (in preparation; arguments of collaborator KD, refereed
by referee R13) uses two local facts about functions `G × G → F_p`. (P), the pair-unit lemma: for
`Φ : G² → K` and `λ, μ, ν ∈ G`, some `U, V, W : G² → K` make
`Φ(λbμcν, d) + U(b, c) + V(b, d) + W(c, d)` constant on `G³` iff `Φ` is separable
(`Φ(s, d) = α(s) + β(d)`), the "only if" under `Hom(G, K) = 0`; hence, for an anchored `h ≠ 0`,
`h(λbμcν, ρdσ) + U(b, c) + V(b, d) + W(c, d)` is never constant and its bias over `F_p` is at
most `|N³ − 1 + ω|/N³`. (K), the class lemma: with `h ~ h′` iff `h − h′` is separable and
`(T_{α,β} h)(s, t) = h(s, αtβ)`, the set `Sep` of `(λ, ρ) ∈ Λ` for which `X₀ + T_{λ,ρ} h` is
separable is empty or a coset of `S ∩ Λ`, where `S` is the stabiliser of the class of `h`; `S`
contains neither `G × 1` nor `1 × G` when `h ≠ 0` is anchored, so `|Sep| ≤ |Λ|/2` for
`Λ = G × 1, 1 × G, G × G`. This file, by collaborator LE, formalises (P) and (K) with these
corollaries, and the bound `|Sep| ≤ |Λ|/5` over `A₅`. It reuses `GadgetCurriculum.NoHom`,
`DegreeTwoLocal.Separable`, `DegreeTwoLocal.Anchored`, `DegreeTwoLocal.eq_zero_of_noHom`,
`DegreeTwoLocal.alternatingGroup_five_noHom`, `AffineLocal.norm_sum_le` and
`AffineLocal.card_alternatingGroup_five`.

Setting. `G` is a group and `K` an abelian group (the paper's `F_p`); `NoHom G K` says that every
homomorphism `G → (K, +)` is trivial. `Separable h` : `h s t = α s + β t`; `Anchored h` :
`h 1 t = 0` and `h s 1 = 0` (both from `DegreeTwoLocal.lean`). The paper's `λ` is written `ℓ`
(`λ` is reserved in Lean); products are left-associated, `ℓ * b * μ * c * ν = λbμcν`.
`SepEq h h'` is the paper's `h ~ h′`. `T α β h s t = h s (α * t * β)` is the paper's
`T_{α,β}`; it composes as `T α β (T α' β' h) = T (α' * α) (β * β') h`, which is the
multiplication of `Gᵐᵒᵖ × G`, so pairs `(λ, ρ)` are encoded as `x = (op λ, ρ) : Gᵐᵒᵖ × G` and
`Tp x h = T (unop x.1) x.2 h`; then `Tp (x * y) h = Tp x (Tp y h)`. Subgroups `Λ` are subgroups
of `Gᵐᵒᵖ × G`: `leftSub G` is `G × 1` (the range of `MonoidHom.inl`), `rightSub G` is `1 × G`
(the range of `MonoidHom.inr`) and `⊤` is `G × G`. `stab h` is `S` and `sepSet X₀ h Λ` is
`Sep = {x ∈ Λ | X₀ + Tp x h separable}`, where `(X₀ + Tp x h)(s, d) = X₀(s, d) + h(s, λdρ)`.
Cardinalities are `Set.ncard` and `Nat.card`; indices are Mathlib's `Subgroup.relIndex`
(`(stab h).relIndex Λ` is the index of `S ∩ Λ` in `Λ`). The bias is written as in
`AffineLocal.lean`: `ω = Complex.exp (2 * π * Complex.I / p)`, exponent `(Z a).val ∈ [0, p)`,
unnormalised sums, `p ≠ 0` (`[NeZero p]`), and `p` prime over `A₅`.

Main statements
1. The pair-unit lemma (P). `const_of_pexider` : under `NoHom G K`, `D(xy) = A(x) + B(y)` forces
   `D` to be constant. `sep_of_pairUnit` : under `NoHom G K`, if
   `Φ(ℓbμcν, d) + U(b, c) + V(b, d) + W(c, d)` is constant, then `Φ` is separable;
   `pairUnit_of_sep` : the converse, with no hypothesis; **`pairUnit_iff`** : the equivalence.
2. Corollaries of (P). `anchored_sep_eq_zero` : an anchored separable function is zero.
   `separable_T_iff` : `T α β h` is separable iff `h` is; `not_separable_T` : for anchored
   `h ≠ 0`, `T α β h` is not separable. **`pairUnit_nonconst`** : under `NoHom G K`, for anchored
   `h ≠ 0`, `h(ℓbμcν, ρdσ) + U(b, c) + V(b, d) + W(c, d)` is not constant, for all `U, V, W`;
   `pairUnit_exists_ne` : it differs somewhere from its value at `(1, 1, 1)`.
   `bias_bound_of_not_sep` : for finite `G` with `NoHom G (ZMod p)` and `Φ` not separable,
   `‖∑_{b,c,d} ω^{Φ(ℓbμcν, d) + U(b,c) + V(b,d) + W(c,d)}‖ ≤ ‖(N³ − 1) + ω‖` (`N = |G|`);
   **`bias_bound`** : the same for `Φ(s, d) = h(s, ρdσ)`, `h ≠ 0` anchored;
   **`bias_bound_alternatingGroup_five`** : over `A₅` (`N = 60`), for every prime `p`.
3. The class lemma (K), algebra. `T_T`, `T_one`, `separable_T` : composition, unit, and
   preservation of separability. `SepEq.refl`, `SepEq.symm`, `SepEq.trans`, `SepEq.T` : `~` is
   an equivalence relation preserved by `T`. `Tp_mul`, `Tp_one` : `Tp` is an action of
   `Gᵐᵒᵖ × G`. `stab h` : the stabiliser `S = {x | Tp x h ~ h}` is a subgroup.
   **`sepSet_eq_coset`** : if `x₀ ∈ Sep`, then `Sep = x₀ (S ∩ Λ)`; **`sepSet_eq_empty_or`** :
   `Sep` is empty or a left coset of `S ∩ Λ`.
4. The class lemma (K), properness. `eq_add_of_sepEq_T` : for anchored `h` with `T α β h ~ h`,
   `h(s, αtβ) = h(s, t) + h(s, αβ)`. `eq_zero_of_left`, `eq_zero_of_right` : under `NoHom G K`,
   if `T α 1 h ~ h` for every `α` (resp. `T 1 β h ~ h` for every `β`), then `h = 0`.
   **`not_leftSub_le_stab`**, **`not_rightSub_le_stab`** : for anchored `h ≠ 0`, `S` contains
   neither `G × 1` nor `1 × G`; `not_le_stab`, `stab_inf_lt` : for every `Λ` containing `G × 1`
   or `1 × G` (in particular the three cases), `S ∩ Λ` is a proper subgroup of `Λ`.
5. The class lemma (K), density. `ncard_sepSet_mul_relIndex` : if `Sep` is non-empty,
   `|Sep| · [Λ : S ∩ Λ] = |Λ|`; **`ncard_sepSet_mul_relIndex_le`** : `|Sep| · [Λ : S ∩ Λ] ≤ |Λ|`
   always. `two_le_relIndex` : for finite `G`, if `Λ ⊄ S`, then `[Λ : S ∩ Λ] ≥ 2`;
   **`two_mul_ncard_sepSet_le`** : for finite `G`, anchored `h ≠ 0` and `Λ ⊇ G × 1` or
   `Λ ⊇ 1 × G`, `2 |Sep| ≤ |Λ|`. The three cases written in `G`: **`two_mul_ncard_left_le`** :
   `2 |{λ | X₀ + h(·, λ ·) separable}| ≤ |G|`; `two_mul_ncard_right_le` :
   `2 |{ρ | X₀ + h(·, · ρ) separable}| ≤ |G|`; `two_mul_ncard_top_le` :
   `2 |{(λ, ρ) | X₀ + h(·, λ · ρ) separable}| ≤ |G|²` (through `mul_ncard_le_of_image`,
   `mul_ncard_left_le`, `mul_ncard_right_le`, `mul_ncard_top_le`).
6. `A₅`. `five_le_index` : in a finite simple group of order `> 24`, every proper subgroup has
   index `≥ 5` (the action on cosets is faithful and `4! = 24`);
   `five_le_index_alternatingGroup_five` : every proper subgroup of `A₅` has index `≥ 5`.
   `five_le_relIndex` : over `A₅`, `[Λ : S ∩ Λ] ≥ 5` for every `Λ ⊇ G × 1` or `Λ ⊇ 1 × G`;
   **`five_mul_ncard_sepSet_le`** : `5 |Sep| ≤ |Λ|`; `five_mul_ncard_left_le`,
   `five_mul_ncard_right_le`, **`five_mul_ncard_top_le`** : the three cases in `A₅`
   (`5 |Sep| ≤ 60`, `60`, `3600`), for every abelian group `K`.

Comparison with the paper. These are the local lemmas (P) and (K) of Lemma 3.2‴ in HOST-MAP
§3.2‴ (collaborator KD's arguments, refereed by referee R13).
- (P) follows the paper's proof: for fixed `d`, `D(s) = Φ(s, d) − Φ(s, 1)` satisfies
  `D(λbμcν) = A(b) + B(c)`, hence `D(xy) = A′(x) + B′(y)` with `x = λbμ`, `y = cν`, so
  `D − D(1)` is additive, hence zero. The paper's second base point `d₀` is taken to be `1`.
  It is stated for every abelian group `K`. "Not constant" is stated both as "no `U, V, W` and
  constant make it constant" and as "it differs from its value at `(1, 1, 1)`".
- The anchored corollary follows the paper: `Φ(s, d) = h(s, ρdσ)` separable gives
  `h(s, t) = α(s) + β(ρ⁻¹tσ⁻¹)`, and an anchored separable function is zero. The last fact is
  proved directly (it needs no hypothesis on `G`); under `NoHom G K` it is also
  `DegreeTwoLocal.anchored_eq_zero_of_D3D3` applied through `DegreeTwoLocal.D3D3_of_sep`. The bias
  bound is stated, more generally, for every non-separable `Φ` (`bias_bound_of_not_sep`).
- (K): the composition law proved is `T α β (T α' β' h) = T (α' α) (β β') h`, as in the paper.
  To make it a group law, pairs live in `Gᵐᵒᵖ × G`; `Λ` is any subgroup of `Gᵐᵒᵖ × G`, and the
  paper's three cases are `leftSub G`, `rightSub G` and `⊤`. The coset is a left coset in
  `Gᵐᵒᵖ × G`: back in pairs of `G × G`, for one (any) `(λ₀, ρ₀) ∈ Sep`, `(λ, ρ) ∈ Sep` iff
  `(λλ₀⁻¹, ρ₀⁻¹ρ) ∈ S ∩ Λ`, where `S = {(α, β) | T_{α,β} h ~ h}`. The properness argument is
  the paper's: anchoring turns `T α 1 h ~ h` for all `α` into `h(s, αt) = h(s, α) + h(s, t)`,
  so each `h(s, ·)` is additive, hence zero; one lemma (`eq_add_of_sepEq_T`) covers both sides.
  Properness and the density bound are stated for every `Λ` containing `G × 1` or `1 × G`,
  which includes the three cases. The density bound is stated without division:
  `2 |Sep| ≤ |Λ|`, and `|Sep| · i ≤ |Λ|` with `i = [Λ : S ∩ Λ]` (an equality when `Sep ≠ ∅`).
- `A₅`: the bound `|Sep| ≤ |Λ|/5` is proved for all three cases. For `G × 1` and `1 × G`,
  `[Λ : S ∩ Λ]` is the index of a proper subgroup of `A₅ᵐᵒᵖ ≅ A₅`, resp. `A₅`
  (`Subgroup.index_comap`), which is `≥ 5` because `A₅` is simple
  (`alternatingGroup.isSimpleGroup_five`) of order `60 > 4!`. For `G × G` no statement on the
  subgroups of `A₅ × A₅` is needed: `[G × G : S] ≥ [G × 1 : S ∩ (G × 1)] ≥ 5`.
- Not formalised: the host-level argument of Lemma 3.2‴ in which (P) and (K) are used (where
  `Φ`, `X₀`, `U`, `V`, `W`, the elements `λ, μ, ν, ρ, σ` and the subgroup `Λ` come from), and
  numerical estimates of the bias bound over `A₅` beyond the closed form `‖(60³ − 1) + ω‖`.

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only.
-/

namespace MatchingLocal

open GadgetCurriculum DegreeTwoLocal
open scoped Real Pointwise

/-! ## The pair-unit lemma (P) -/

section PairUnit

variable {G : Type*} [Group G] {K : Type*} [AddCommGroup K]

/-- Under `NoHom G K`, a map `D : G → K` with `D(xy) = A(x) + B(y)` for all `x, y` is constant:
`D − D(1)` is additive. -/
theorem const_of_pexider (hG : NoHom G K) {D A B : G → K} (hD : ∀ x y, D (x * y) = A x + B y)
    (g : G) : D g = D 1 := by
  have e3 := hD 1 1
  simp only [mul_one] at e3
  have := DegreeTwoLocal.eq_zero_of_noHom hG (χ := fun g => D g - D 1) (fun x y => by
    have e4 := hD x 1
    have e5 := hD 1 y
    simp only [mul_one, one_mul] at e4 e5
    linear_combination (norm := abel) hD x y - e4 - e5 + e3) g
  exact sub_eq_zero.1 this

/-- **Pair-unit lemma (P), "only if".** Under `NoHom G K`, if
`Φ(ℓbμcν, d) + U(b, c) + V(b, d) + W(c, d)` is constant on `G³`, then `Φ` is separable:
`Φ(s, d) = Φ(s, 1) + (Φ(1, d) − Φ(1, 1))`. -/
theorem sep_of_pairUnit (hG : NoHom G K) {Φ : G → G → K} {ℓ μ ν : G} {U V W : G → G → K}
    {z : K} (hZ : ∀ b c d, Φ (ℓ * b * μ * c * ν) d + U b c + V b d + W c d = z) :
    Separable Φ := by
  -- for fixed `d`, `D(s) = Φ(s, d) − Φ(s, 1)` satisfies `D(xy) = A′(x) + B′(y)`
  have key : ∀ d s, Φ s d - Φ s 1 = Φ 1 d - Φ 1 1 := fun d =>
    const_of_pexider hG (D := fun s => Φ s d - Φ s 1)
      (A := fun x => V (ℓ⁻¹ * x * μ⁻¹) 1 - V (ℓ⁻¹ * x * μ⁻¹) d)
      (B := fun y => W (y * ν⁻¹) 1 - W (y * ν⁻¹) d) fun x y => by
        have e1 := hZ (ℓ⁻¹ * x * μ⁻¹) (y * ν⁻¹) d
        have e2 := hZ (ℓ⁻¹ * x * μ⁻¹) (y * ν⁻¹) 1
        have hxy : ℓ * (ℓ⁻¹ * x * μ⁻¹) * μ * (y * ν⁻¹) * ν = x * y := by group
        rw [hxy] at e1 e2
        linear_combination (norm := abel) e1 - e2
  refine ⟨fun s => Φ s 1, fun d => Φ 1 d - Φ 1 1, fun s d => ?_⟩
  show Φ s d = Φ s 1 + (Φ 1 d - Φ 1 1)
  linear_combination (norm := abel) key d s

/-- **Pair-unit lemma (P), "if".** If `Φ(s, d) = α(s) + β(d)`, then with
`U(b, c) = −α(ℓbμcν)`, `V(b, d) = −β(d)` and `W = 0`, the function
`Φ(ℓbμcν, d) + U(b, c) + V(b, d) + W(c, d)` is constant (zero). No hypothesis on `G`. -/
theorem pairUnit_of_sep {Φ : G → G → K} (hs : Separable Φ) (ℓ μ ν : G) :
    ∃ (U V W : G → G → K) (z : K),
      ∀ b c d, Φ (ℓ * b * μ * c * ν) d + U b c + V b d + W c d = z := by
  obtain ⟨α, β, hs⟩ := hs
  exact ⟨fun b c => -α (ℓ * b * μ * c * ν), fun _ d => -β d, 0, 0, fun b c d => by
    simp only [hs, Pi.zero_apply]
    abel⟩

/-- **Pair-unit lemma (P).** Under `NoHom G K`, for every `Φ : G → G → K` and `ℓ, μ, ν ∈ G`,
some `U, V, W : G → G → K` make `Φ(ℓbμcν, d) + U(b, c) + V(b, d) + W(c, d)` constant on `G³` iff
`Φ` is separable. -/
theorem pairUnit_iff (hG : NoHom G K) (Φ : G → G → K) (ℓ μ ν : G) :
    (∃ (U V W : G → G → K) (z : K),
      ∀ b c d, Φ (ℓ * b * μ * c * ν) d + U b c + V b d + W c d = z) ↔ Separable Φ :=
  ⟨fun ⟨_, _, _, _, hZ⟩ => sep_of_pairUnit hG hZ, fun hs => pairUnit_of_sep hs ℓ μ ν⟩

end PairUnit

/-! ## Separable functions and the relation `~` -/

section Sep

variable {G : Type*} {K : Type*} [AddCommGroup K]

/-- Separability is invariant under pointwise equality. -/
theorem separable_congr {h h' : G → G → K} (hs : Separable h) (e : ∀ s t, h s t = h' s t) :
    Separable h' := by
  obtain ⟨α, β, hs⟩ := hs
  exact ⟨α, β, fun s t => (e s t).symm.trans (hs s t)⟩

/-- A sum of separable functions is separable. -/
theorem separable_add {h h' : G → G → K} (hs : Separable h) (hs' : Separable h') :
    Separable fun s t => h s t + h' s t := by
  obtain ⟨α, β, hs⟩ := hs
  obtain ⟨α', β', hs'⟩ := hs'
  refine ⟨fun s => α s + α' s, fun t => β t + β' t, fun s t => ?_⟩
  simp only [hs, hs']
  abel

/-- A difference of separable functions is separable. -/
theorem separable_sub {h h' : G → G → K} (hs : Separable h) (hs' : Separable h') :
    Separable fun s t => h s t - h' s t := by
  obtain ⟨α, β, hs⟩ := hs
  obtain ⟨α', β', hs'⟩ := hs'
  refine ⟨fun s => α s - α' s, fun t => β t - β' t, fun s t => ?_⟩
  simp only [hs, hs']
  abel

/-- The paper's `h ~ h′`: `h − h′` is separable. -/
def SepEq (h h' : G → G → K) : Prop := Separable fun s t => h s t - h' s t

/-- `h ~ h`. -/
theorem SepEq.refl (h : G → G → K) : SepEq h h :=
  ⟨0, 0, fun s t => by simp⟩

/-- `h ~ h′` implies `h′ ~ h`. -/
theorem SepEq.symm {h h' : G → G → K} (e : SepEq h h') : SepEq h' h := by
  obtain ⟨α, β, e⟩ := e
  refine ⟨fun s => -α s, fun t => -β t, fun s t => ?_⟩
  have e1 : h s t - h' s t = α s + β t := e s t
  show h' s t - h s t = -α s + -β t
  linear_combination (norm := abel) -e1

/-- `h ~ h′` and `h′ ~ h″` imply `h ~ h″`. -/
theorem SepEq.trans {h h' h'' : G → G → K} (e : SepEq h h') (e' : SepEq h' h'') :
    SepEq h h'' :=
  separable_congr (separable_add e e') fun s t => by abel

end Sep

/-! ## The shift `T` and the corollaries of (P) -/

section Shift

variable {G : Type*} [Group G] {K : Type*} [AddCommGroup K]

/-- An anchored separable function is zero (no hypothesis on `G`). -/
theorem anchored_sep_eq_zero {h : G → G → K} (ha : Anchored h) (hs : Separable h) : h = 0 := by
  obtain ⟨α, β, hs⟩ := hs
  funext u v
  rw [Pi.zero_apply, Pi.zero_apply]
  linear_combination (norm := abel) hs u v - hs 1 v - hs u 1 + hs 1 1 + ha.1 v + ha.2 u - ha.1 1

/-- The paper's `T_{α,β}`: `(T α β h)(s, t) = h(s, αtβ)`. -/
def T {L : Type*} (α β : G) (h : G → G → L) : G → G → L := fun s t => h s (α * t * β)

/-- Composition of shifts: `T α β ∘ T α' β' = T (α' α) (β β')`. -/
theorem T_T {L : Type*} (α β α' β' : G) (h : G → G → L) :
    T α β (T α' β' h) = T (α' * α) (β * β') h := by
  funext s t
  simp only [T, mul_assoc]

/-- `T 1 1` is the identity. -/
theorem T_one {L : Type*} (h : G → G → L) : T 1 1 h = h := by
  funext s t
  simp only [T, one_mul, mul_one]

/-- `T` preserves separability. -/
theorem separable_T {h : G → G → K} (hs : Separable h) (α β : G) : Separable (T α β h) := by
  obtain ⟨a, b, hs⟩ := hs
  exact ⟨a, fun t => b (α * t * β), fun s t => hs s (α * t * β)⟩

/-- `T α β h` is separable iff `h` is (`T α⁻¹ β⁻¹` undoes `T α β`). -/
theorem separable_T_iff (α β : G) {h : G → G → K} : Separable (T α β h) ↔ Separable h := by
  refine ⟨fun hs => ?_, fun hs => separable_T hs α β⟩
  have := separable_T hs α⁻¹ β⁻¹
  rwa [T_T, mul_inv_cancel, inv_mul_cancel, T_one] at this

/-- For anchored `h ≠ 0`, no shift `T α β h` is separable. -/
theorem not_separable_T {h : G → G → K} (ha : Anchored h) (hh : h ≠ 0) (α β : G) :
    ¬ Separable (T α β h) := fun hs => hh (anchored_sep_eq_zero ha ((separable_T_iff α β).1 hs))

/-- **Corollary of (P), non-constancy.** Under `NoHom G K`, for anchored `h ≠ 0` and all
`ℓ, μ, ν, ρ, σ ∈ G`, no `U, V, W : G → G → K` make
`h(ℓbμcν, ρdσ) + U(b, c) + V(b, d) + W(c, d)` constant on `G³`. -/
theorem pairUnit_nonconst (hG : NoHom G K) {h : G → G → K} (ha : Anchored h) (hh : h ≠ 0)
    (ℓ μ ν ρ σ : G) :
    ¬ ∃ (U V W : G → G → K) (z : K),
      ∀ b c d, h (ℓ * b * μ * c * ν) (ρ * d * σ) + U b c + V b d + W c d = z :=
  fun ⟨_, _, _, _, hZ⟩ => not_separable_T ha hh ρ σ (sep_of_pairUnit hG (Φ := T ρ σ h) hZ)

/-- **Corollary of (P), non-constancy, pointwise form.** Under `NoHom G K`, for anchored
`h ≠ 0` and all `U, V, W`, the function `Z(b, c, d) = h(ℓbμcν, ρdσ) + U(b, c) + V(b, d) + W(c, d)`
differs somewhere from `Z(1, 1, 1)`. -/
theorem pairUnit_exists_ne (hG : NoHom G K) {h : G → G → K} (ha : Anchored h) (hh : h ≠ 0)
    (ℓ μ ν ρ σ : G) (U V W : G → G → K) :
    ∃ b c d, h (ℓ * b * μ * c * ν) (ρ * d * σ) + U b c + V b d + W c d ≠
      h (ℓ * 1 * μ * 1 * ν) (ρ * 1 * σ) + U 1 1 + V 1 1 + W 1 1 := by
  by_contra H
  simp only [not_exists, ne_eq, not_not] at H
  exact pairUnit_nonconst hG ha hh ℓ μ ν ρ σ ⟨U, V, W, _, H⟩

end Shift

/-! ## The bias bound -/

section Bias

variable {G : Type*} [Group G] [Fintype G] {p : ℕ} [NeZero p]

/-- **Bias bound, non-separable form.** For a finite group `G` with `Hom(G, Z_p) = 0`, a
non-separable `Φ : G → G → ZMod p` and arbitrary `U, V, W`,
`‖∑_{b,c,d} ω^{Φ(ℓbμcν, d) + U(b,c) + V(b,d) + W(c,d)}‖ ≤ ‖(|G|³ − 1) + ω‖`. -/
theorem bias_bound_of_not_sep (hG : NoHom G (ZMod p)) {Φ : G → G → ZMod p} (hΦ : ¬ Separable Φ)
    (ℓ μ ν : G) (U V W : G → G → ZMod p) :
    ‖∑ b, ∑ c, ∑ d, Complex.exp (2 * π * Complex.I / p) ^
        (Φ (ℓ * b * μ * c * ν) d + U b c + V b d + W c d).val‖ ≤
      ‖((Fintype.card G : ℂ) ^ 3 - 1) + Complex.exp (2 * π * Complex.I / p)‖ := by
  have hne : ∃ b c d, Φ (ℓ * b * μ * c * ν) d + U b c + V b d + W c d ≠
      Φ (ℓ * 1 * μ * 1 * ν) 1 + U 1 1 + V 1 1 + W 1 1 := by
    by_contra H
    simp only [not_exists, ne_eq, not_not] at H
    exact hΦ (sep_of_pairUnit hG H)
  obtain ⟨b, c, d, hne⟩ := hne
  have H := AffineLocal.norm_sum_le (α := G × G × G)
    (Z := fun q => Φ (ℓ * q.1 * μ * q.2.1 * ν) q.2.2 + U q.1 q.2.1 + V q.1 q.2.2 + W q.2.1 q.2.2)
    ⟨(b, c, d), (1, 1, 1), hne⟩
  simp only [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul] at H
  convert H using 4
  ring

/-- **Bias bound.** For a finite group `G` with `Hom(G, Z_p) = 0`, an anchored
`h : G → G → ZMod p` with `h ≠ 0` and arbitrary `U, V, W : G → G → ZMod p`,
`‖∑_{b,c,d} ω^{h(ℓbμcν, ρdσ) + U(b,c) + V(b,d) + W(c,d)}‖ ≤ ‖(|G|³ − 1) + ω‖`. -/
theorem bias_bound (hG : NoHom G (ZMod p)) {h : G → G → ZMod p} (ha : Anchored h) (hh : h ≠ 0)
    (ℓ μ ν ρ σ : G) (U V W : G → G → ZMod p) :
    ‖∑ b, ∑ c, ∑ d, Complex.exp (2 * π * Complex.I / p) ^
        (h (ℓ * b * μ * c * ν) (ρ * d * σ) + U b c + V b d + W c d).val‖ ≤
      ‖((Fintype.card G : ℂ) ^ 3 - 1) + Complex.exp (2 * π * Complex.I / p)‖ :=
  bias_bound_of_not_sep hG (Φ := T ρ σ h) (not_separable_T ha hh ρ σ) ℓ μ ν U V W

end Bias

/-- **Bias bound over `A₅`**, for every prime `p`: for an anchored `h : A₅ → A₅ → ZMod p` with
`h ≠ 0` and arbitrary `U, V, W`,
`‖∑_{b,c,d} ω^{h(ℓbμcν, ρdσ) + U(b,c) + V(b,d) + W(c,d)}‖ ≤ ‖(60³ − 1) + ω‖`. -/
theorem bias_bound_alternatingGroup_five {p : ℕ} [Fact p.Prime]
    {h : alternatingGroup (Fin 5) → alternatingGroup (Fin 5) → ZMod p} (ha : Anchored h)
    (hh : h ≠ 0) (ℓ μ ν ρ σ : alternatingGroup (Fin 5))
    (U V W : alternatingGroup (Fin 5) → alternatingGroup (Fin 5) → ZMod p) :
    ‖∑ b, ∑ c, ∑ d, Complex.exp (2 * π * Complex.I / p) ^
        (h (ℓ * b * μ * c * ν) (ρ * d * σ) + U b c + V b d + W c d).val‖ ≤
      ‖((60 : ℂ) ^ 3 - 1) + Complex.exp (2 * π * Complex.I / p)‖ := by
  have H := bias_bound alternatingGroup_five_noHom ha hh ℓ μ ν ρ σ U V W
  rwa [AffineLocal.card_alternatingGroup_five, Nat.cast_ofNat] at H

/-! ## The class lemma (K) -/

section Class

variable {G : Type*} [Group G] {K : Type*} [AddCommGroup K]

/-- `T` preserves `~`. -/
theorem SepEq.T {h h' : G → G → K} (e : SepEq h h') (α β : G) : SepEq (T α β h) (T α β h') :=
  separable_T e α β

/-- The shift by a pair `x = (op λ, ρ) : Gᵐᵒᵖ × G`: `(Tp x h)(s, t) = h(s, λtρ)`. -/
def Tp {L : Type*} (x : Gᵐᵒᵖ × G) (h : G → G → L) : G → G → L :=
  T (MulOpposite.unop x.1) x.2 h

/-- `Tp` is an action of `Gᵐᵒᵖ × G`: `Tp (x * y) = Tp x ∘ Tp y` (this is `T_T`). -/
theorem Tp_mul {L : Type*} (x y : Gᵐᵒᵖ × G) (h : G → G → L) : Tp (x * y) h = Tp x (Tp y h) := by
  simp only [Tp, T_T, Prod.fst_mul, Prod.snd_mul, MulOpposite.unop_mul]

/-- `Tp 1` is the identity. -/
theorem Tp_one {L : Type*} (h : G → G → L) : Tp 1 h = h := T_one h

/-- `Tp x⁻¹` undoes `Tp x`. -/
theorem Tp_inv_mul {L : Type*} (x : Gᵐᵒᵖ × G) (h : G → G → L) : Tp x⁻¹ (Tp x h) = h := by
  rw [← Tp_mul, inv_mul_cancel, Tp_one]

/-- The stabiliser `S = {x | Tp x h ~ h}` of the class of `h`, a subgroup of `Gᵐᵒᵖ × G`. -/
def stab (h : G → G → K) : Subgroup (Gᵐᵒᵖ × G) where
  carrier := {x | SepEq (Tp x h) h}
  mul_mem' {x y} hx hy := by
    change SepEq (Tp (x * y) h) h
    rw [Tp_mul]
    exact (SepEq.T hy _ _).trans hx
  one_mem' := by
    change SepEq (Tp 1 h) h
    rw [Tp_one]
    exact SepEq.refl h
  inv_mem' {x} hx := by
    change SepEq (Tp x⁻¹ h) h
    have := SepEq.T (hx : SepEq (Tp x h) h) (MulOpposite.unop x⁻¹.1) x⁻¹.2
    exact (show SepEq (Tp x⁻¹ (Tp x h)) (Tp x⁻¹ h) from this).symm.trans
      (by rw [Tp_inv_mul]; exact SepEq.refl h)

/-- Membership in the stabiliser. -/
theorem mem_stab {h : G → G → K} {x : Gᵐᵒᵖ × G} : x ∈ stab h ↔ SepEq (Tp x h) h := Iff.rfl

/-- The paper's `Sep = {(λ, ρ) ∈ Λ | X₀ + T_{λ,ρ} h separable}`. -/
def sepSet (X₀ h : G → G → K) (Λ : Subgroup (Gᵐᵒᵖ × G)) : Set (Gᵐᵒᵖ × G) :=
  {x | x ∈ Λ ∧ Separable fun s d => X₀ s d + Tp x h s d}

/-- **Class lemma (K), coset form.** If `x₀ ∈ Sep`, then `Sep = x₀ (S ∩ Λ)`. -/
theorem sepSet_eq_coset {X₀ h : G → G → K} {Λ : Subgroup (Gᵐᵒᵖ × G)} {x₀ : Gᵐᵒᵖ × G}
    (hx₀ : x₀ ∈ sepSet X₀ h Λ) :
    sepSet X₀ h Λ = x₀ • ((stab h ⊓ Λ : Subgroup (Gᵐᵒᵖ × G)) : Set (Gᵐᵒᵖ × G)) := by
  ext x
  rw [mem_leftCoset_iff, SetLike.mem_coe, Subgroup.mem_inf, mem_stab]
  constructor
  · rintro ⟨hxΛ, hxs⟩
    refine ⟨?_, Λ.mul_mem (Λ.inv_mem hx₀.1) hxΛ⟩
    -- `Tp x h ~ Tp x₀ h`; apply `Tp x₀⁻¹`
    have e : SepEq (Tp x h) (Tp x₀ h) :=
      separable_congr (separable_sub hxs hx₀.2) fun s t => by abel
    have := SepEq.T e (MulOpposite.unop x₀⁻¹.1) x₀⁻¹.2
    change SepEq (Tp x₀⁻¹ (Tp x h)) (Tp x₀⁻¹ (Tp x₀ h)) at this
    rwa [← Tp_mul, Tp_inv_mul] at this
  · rintro ⟨hs, hΛ⟩
    have hx : x₀ * (x₀⁻¹ * x) = x := mul_inv_cancel_left x₀ x
    refine ⟨hx ▸ Λ.mul_mem hx₀.1 hΛ, ?_⟩
    -- `Tp x h ~ Tp x₀ h`, and `X₀ + Tp x₀ h` is separable
    have e := SepEq.T hs (MulOpposite.unop x₀.1) x₀.2
    change SepEq (Tp x₀ (Tp (x₀⁻¹ * x) h)) (Tp x₀ h) at e
    rw [← Tp_mul, hx] at e
    exact separable_congr (separable_add hx₀.2 e) fun s t => by abel

/-- **Class lemma (K).** `Sep` is empty or a left coset of `S ∩ Λ`. -/
theorem sepSet_eq_empty_or (X₀ h : G → G → K) (Λ : Subgroup (Gᵐᵒᵖ × G)) :
    sepSet X₀ h Λ = ∅ ∨
      ∃ x₀ ∈ Λ, sepSet X₀ h Λ = x₀ • ((stab h ⊓ Λ : Subgroup (Gᵐᵒᵖ × G)) : Set (Gᵐᵒᵖ × G)) := by
  rcases (sepSet X₀ h Λ).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
  · exact Or.inl he
  · exact Or.inr ⟨x₀, hx₀.1, sepSet_eq_coset hx₀⟩

/-- If `Sep` is non-empty, `|Sep| · [Λ : S ∩ Λ] = |Λ|`. -/
theorem ncard_sepSet_mul_relIndex {X₀ h : G → G → K} {Λ : Subgroup (Gᵐᵒᵖ × G)}
    (hne : (sepSet X₀ h Λ).Nonempty) :
    (sepSet X₀ h Λ).ncard * (stab h).relIndex Λ = Nat.card Λ := by
  obtain ⟨x₀, hx₀⟩ := hne
  rw [sepSet_eq_coset hx₀, Set.ncard_smul_set, ← Subgroup.relIndex_mul_card (stab h) Λ,
    mul_comm, ← Nat.card_coe_set_eq]
  rfl

/-- **Class lemma (K), density.** `|Sep| · [Λ : S ∩ Λ] ≤ |Λ|`. -/
theorem ncard_sepSet_mul_relIndex_le (X₀ h : G → G → K) (Λ : Subgroup (Gᵐᵒᵖ × G)) :
    (sepSet X₀ h Λ).ncard * (stab h).relIndex Λ ≤ Nat.card Λ := by
  rcases (sepSet X₀ h Λ).eq_empty_or_nonempty with he | hne
  · simp [he]
  · exact (ncard_sepSet_mul_relIndex hne).le

/-- Anchoring: if `h` is anchored and `T α β h ~ h`, then `h(s, αtβ) = h(s, t) + h(s, αβ)`. -/
theorem eq_add_of_sepEq_T {h : G → G → K} (ha : Anchored h) {α β : G} (hS : SepEq (T α β h) h)
    (s t : G) : h s (α * t * β) = h s t + h s (α * β) := by
  obtain ⟨a, b, hab⟩ := hS
  have e1 : h s (α * t * β) - h s t = a s + b t := hab s t
  have e2 : h 1 (α * t * β) - h 1 t = a 1 + b t := hab 1 t
  have e3 : h s (α * 1 * β) - h s 1 = a s + b 1 := hab s 1
  have e4 : h 1 (α * 1 * β) - h 1 1 = a 1 + b 1 := hab 1 1
  rw [mul_one] at e3 e4
  linear_combination (norm := abel) e1 - e2 - e3 + e4 + ha.1 (α * t * β) - ha.1 t - ha.2 s -
    ha.1 (α * β) + ha.1 1

/-- Under `NoHom G K`, if `h` is anchored and `T α 1 h ~ h` for every `α`, then `h = 0`: each
`h(s, ·)` is additive. -/
theorem eq_zero_of_left (hG : NoHom G K) {h : G → G → K} (ha : Anchored h)
    (hS : ∀ α : G, SepEq (T α 1 h) h) : h = 0 := by
  funext s t
  refine DegreeTwoLocal.eq_zero_of_noHom hG (χ := h s) (fun x y => ?_) t
  have e := eq_add_of_sepEq_T ha (hS x) s y
  rw [mul_one, mul_one] at e
  rw [e, add_comm]

/-- Under `NoHom G K`, if `h` is anchored and `T 1 β h ~ h` for every `β`, then `h = 0`: each
`h(s, ·)` is additive. -/
theorem eq_zero_of_right (hG : NoHom G K) {h : G → G → K} (ha : Anchored h)
    (hS : ∀ β : G, SepEq (T 1 β h) h) : h = 0 := by
  funext s t
  refine DegreeTwoLocal.eq_zero_of_noHom hG (χ := h s) (fun x y => ?_) t
  have e := eq_add_of_sepEq_T ha (hS y) s x
  rwa [one_mul, one_mul] at e

/-- The subgroup `G × 1 = {(op λ, 1)}` of `Gᵐᵒᵖ × G`. -/
def leftSub (G : Type*) [Group G] : Subgroup (Gᵐᵒᵖ × G) := (MonoidHom.inl Gᵐᵒᵖ G).range

/-- The subgroup `1 × G = {(1, ρ)}` of `Gᵐᵒᵖ × G`. -/
def rightSub (G : Type*) [Group G] : Subgroup (Gᵐᵒᵖ × G) := (MonoidHom.inr Gᵐᵒᵖ G).range

/-- **Class lemma (K), properness on the left.** Under `NoHom G K`, for anchored `h ≠ 0`, the
stabiliser `S` does not contain `G × 1`. -/
theorem not_leftSub_le_stab (hG : NoHom G K) {h : G → G → K} (ha : Anchored h) (hh : h ≠ 0) :
    ¬ leftSub G ≤ stab h := fun hle =>
  hh (eq_zero_of_left hG ha fun α =>
    hle (show (MulOpposite.op α, (1 : G)) ∈ leftSub G from ⟨_, rfl⟩))

/-- **Class lemma (K), properness on the right.** Under `NoHom G K`, for anchored `h ≠ 0`, the
stabiliser `S` does not contain `1 × G`. -/
theorem not_rightSub_le_stab (hG : NoHom G K) {h : G → G → K} (ha : Anchored h) (hh : h ≠ 0) :
    ¬ rightSub G ≤ stab h := fun hle =>
  hh (eq_zero_of_right hG ha fun β =>
    hle (show ((1 : Gᵐᵒᵖ), β) ∈ rightSub G from ⟨_, rfl⟩))

/-- Under `NoHom G K`, for anchored `h ≠ 0` and every `Λ` containing `G × 1` or `1 × G` (in
particular `Λ = G × 1, 1 × G, G × G`), `Λ` is not contained in `S`. -/
theorem not_le_stab (hG : NoHom G K) {h : G → G → K} (ha : Anchored h) (hh : h ≠ 0)
    {Λ : Subgroup (Gᵐᵒᵖ × G)} (hΛ : leftSub G ≤ Λ ∨ rightSub G ≤ Λ) : ¬ Λ ≤ stab h := by
  rintro hle
  rcases hΛ with hΛ | hΛ
  · exact not_leftSub_le_stab hG ha hh (hΛ.trans hle)
  · exact not_rightSub_le_stab hG ha hh (hΛ.trans hle)

/-- Under the same hypotheses, `S ∩ Λ` is a proper subgroup of `Λ`. -/
theorem stab_inf_lt (hG : NoHom G K) {h : G → G → K} (ha : Anchored h) (hh : h ≠ 0)
    {Λ : Subgroup (Gᵐᵒᵖ × G)} (hΛ : leftSub G ≤ Λ ∨ rightSub G ≤ Λ) : stab h ⊓ Λ < Λ :=
  inf_lt_right.2 (not_le_stab hG ha hh hΛ)

/-- For finite `G`, if `Λ ⊄ S`, then `[Λ : S ∩ Λ] ≥ 2`. -/
theorem two_le_relIndex [Finite G] {h : G → G → K} {Λ : Subgroup (Gᵐᵒᵖ × G)}
    (hΛ : ¬ Λ ≤ stab h) : 2 ≤ (stab h).relIndex Λ := by
  have : Finite Gᵐᵒᵖ := Finite.of_equiv G MulOpposite.opEquiv
  have h0 : (stab h).relIndex Λ ≠ 0 := Subgroup.index_ne_zero_of_finite
  have h1 : (stab h).relIndex Λ ≠ 1 := fun e => hΛ (Subgroup.relIndex_eq_one.1 e)
  omega

/-- **Class lemma (K), density `1/2`.** For a finite group `G` with `NoHom G K`, an anchored
`h ≠ 0`, every `X₀` and every `Λ` containing `G × 1` or `1 × G`, `2 |Sep| ≤ |Λ|`. -/
theorem two_mul_ncard_sepSet_le [Finite G] (hG : NoHom G K) {h : G → G → K} (ha : Anchored h)
    (hh : h ≠ 0) (X₀ : G → G → K) {Λ : Subgroup (Gᵐᵒᵖ × G)}
    (hΛ : leftSub G ≤ Λ ∨ rightSub G ≤ Λ) : 2 * (sepSet X₀ h Λ).ncard ≤ Nat.card Λ := by
  have h2 := two_le_relIndex (not_le_stab hG ha hh hΛ)
  have := ncard_sepSet_mul_relIndex_le X₀ h Λ
  nlinarith

/-- Transport of the density bound along a parametrisation `f : ι → Gᵐᵒᵖ × G` of `Λ`: if
`c ≤ [Λ : S ∩ Λ]`, then `c · |{i | X₀ + Tp (f i) h separable}| ≤ |ι|`. -/
theorem mul_ncard_le_of_image {ι : Type*} {X₀ h : G → G → K} {Λ : Subgroup (Gᵐᵒᵖ × G)} {c : ℕ}
    (hc : c ≤ (stab h).relIndex Λ) {f : ι → Gᵐᵒᵖ × G} (hf : Function.Injective f)
    (hΛ : ∀ x, x ∈ Λ ↔ ∃ i, f i = x) {P : ι → Prop}
    (hP : ∀ i, (Separable fun s d => X₀ s d + Tp (f i) h s d) ↔ P i) :
    c * {i | P i}.ncard ≤ Nat.card ι := by
  have himg : sepSet X₀ h Λ = f '' {i | P i} := by
    ext x
    constructor
    · rintro ⟨hx, hs⟩
      obtain ⟨i, rfl⟩ := (hΛ x).1 hx
      exact ⟨i, (hP i).1 hs, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(hΛ _).2 ⟨i, rfl⟩, (hP i).2 hi⟩
  have hcard : Nat.card Λ = Nat.card ι := by
    have e : (Λ : Set (Gᵐᵒᵖ × G)) = f '' Set.univ := by
      ext x
      simp only [SetLike.mem_coe, hΛ, Set.image_univ, Set.mem_range]
    rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, e, Set.ncard_image_of_injective _ hf,
      Set.ncard_univ]
  have := ncard_sepSet_mul_relIndex_le X₀ h Λ
  rw [himg, Set.ncard_image_of_injective _ hf, hcard] at this
  nlinarith

/-- `G × 1` is parametrised by `λ ↦ (op λ, 1)`. -/
theorem mem_leftSub_iff (x : Gᵐᵒᵖ × G) :
    x ∈ leftSub G ↔ ∃ α : G, (MulOpposite.op α, (1 : G)) = x :=
  ⟨fun ⟨y, hy⟩ => ⟨MulOpposite.unop y, hy⟩, fun ⟨α, hα⟩ => ⟨MulOpposite.op α, hα⟩⟩

/-- `1 × G` is parametrised by `ρ ↦ (1, ρ)`. -/
theorem mem_rightSub_iff (x : Gᵐᵒᵖ × G) :
    x ∈ rightSub G ↔ ∃ ρ : G, ((1 : Gᵐᵒᵖ), ρ) = x :=
  ⟨fun ⟨y, hy⟩ => ⟨y, hy⟩, fun ⟨ρ, hρ⟩ => ⟨ρ, hρ⟩⟩

/-- `G × G` is parametrised by `(λ, ρ) ↦ (op λ, ρ)`. -/
theorem mem_top_iff_exists (x : Gᵐᵒᵖ × G) :
    x ∈ (⊤ : Subgroup (Gᵐᵒᵖ × G)) ↔ ∃ q : G × G, (MulOpposite.op q.1, q.2) = x :=
  ⟨fun _ => ⟨(MulOpposite.unop x.1, x.2), rfl⟩, fun _ => Subgroup.mem_top x⟩

/-- The case `Λ = G × 1`, written in `G`: if `c ≤ [G × 1 : S ∩ (G × 1)]`, then
`c · |{λ | X₀ + h(·, λ ·) separable}| ≤ |G|`. -/
theorem mul_ncard_left_le {X₀ h : G → G → K} {c : ℕ}
    (hc : c ≤ (stab h).relIndex (leftSub G)) :
    c * {α : G | Separable fun s d => X₀ s d + h s (α * d)}.ncard ≤ Nat.card G :=
  mul_ncard_le_of_image (X₀ := X₀) hc (f := fun α => (MulOpposite.op α, (1 : G)))
    (fun _ _ e => MulOpposite.op_injective (congrArg Prod.fst e)) mem_leftSub_iff
    fun α => by simp only [Tp, T, MulOpposite.unop_op, mul_one]

/-- The case `Λ = 1 × G`, written in `G`: if `c ≤ [1 × G : S ∩ (1 × G)]`, then
`c · |{ρ | X₀ + h(·, · ρ) separable}| ≤ |G|`. -/
theorem mul_ncard_right_le {X₀ h : G → G → K} {c : ℕ}
    (hc : c ≤ (stab h).relIndex (rightSub G)) :
    c * {ρ : G | Separable fun s d => X₀ s d + h s (d * ρ)}.ncard ≤ Nat.card G :=
  mul_ncard_le_of_image (X₀ := X₀) hc (f := fun ρ => ((1 : Gᵐᵒᵖ), ρ))
    (fun _ _ e => congrArg Prod.snd e) mem_rightSub_iff
    fun ρ => by simp only [Tp, T, MulOpposite.unop_one, one_mul]

/-- The case `Λ = G × G`, written in `G × G`: if `c ≤ [G × G : S]`, then
`c · |{(λ, ρ) | X₀ + h(·, λ · ρ) separable}| ≤ |G|²`. -/
theorem mul_ncard_top_le {X₀ h : G → G → K} {c : ℕ} (hc : c ≤ (stab h).relIndex ⊤) :
    c * {q : G × G | Separable fun s d => X₀ s d + h s (q.1 * d * q.2)}.ncard ≤
      Nat.card G ^ 2 := by
  have := mul_ncard_le_of_image (X₀ := X₀) hc (f := fun q : G × G => (MulOpposite.op q.1, q.2))
    (fun q q' e => Prod.ext (MulOpposite.op_injective (congrArg Prod.fst e))
      (congrArg Prod.snd e :)) mem_top_iff_exists
    (P := fun q => Separable fun s d => X₀ s d + h s (q.1 * d * q.2))
    fun q => by simp only [Tp, T, MulOpposite.unop_op]
  rwa [Nat.card_prod, ← sq] at this

/-- **Class lemma (K), density, `Λ = G × 1`.** For a finite group `G` with `NoHom G K` and an
anchored `h ≠ 0`, `2 |{λ ∈ G | X₀ + h(·, λ ·) separable}| ≤ |G|`. -/
theorem two_mul_ncard_left_le [Finite G] (hG : NoHom G K) {h : G → G → K} (ha : Anchored h)
    (hh : h ≠ 0) (X₀ : G → G → K) :
    2 * {α : G | Separable fun s d => X₀ s d + h s (α * d)}.ncard ≤ Nat.card G :=
  mul_ncard_left_le (two_le_relIndex (not_leftSub_le_stab hG ha hh))

/-- **Class lemma (K), density, `Λ = 1 × G`.** For a finite group `G` with `NoHom G K` and an
anchored `h ≠ 0`, `2 |{ρ ∈ G | X₀ + h(·, · ρ) separable}| ≤ |G|`. -/
theorem two_mul_ncard_right_le [Finite G] (hG : NoHom G K) {h : G → G → K} (ha : Anchored h)
    (hh : h ≠ 0) (X₀ : G → G → K) :
    2 * {ρ : G | Separable fun s d => X₀ s d + h s (d * ρ)}.ncard ≤ Nat.card G :=
  mul_ncard_right_le (two_le_relIndex (not_rightSub_le_stab hG ha hh))

/-- **Class lemma (K), density, `Λ = G × G`.** For a finite group `G` with `NoHom G K` and an
anchored `h ≠ 0`, `2 |{(λ, ρ) ∈ G × G | X₀ + h(·, λ · ρ) separable}| ≤ |G|²`. -/
theorem two_mul_ncard_top_le [Finite G] (hG : NoHom G K) {h : G → G → K} (ha : Anchored h)
    (hh : h ≠ 0) (X₀ : G → G → K) :
    2 * {q : G × G | Separable fun s d => X₀ s d + h s (q.1 * d * q.2)}.ncard ≤
      Nat.card G ^ 2 :=
  mul_ncard_top_le (two_le_relIndex (not_le_stab hG ha hh (Or.inl le_top)))

end Class

/-! ## `A₅`: density `1/5` -/

section A5

/-- In a finite simple group of order `> 24`, every proper subgroup `H` has index `≥ 5`: the
action on `Γ ⧸ H` has kernel `H.normalCore ≤ H`, which is trivial by simplicity, so `Γ` embeds
in `Perm (Γ ⧸ H)`, of order `[Γ : H]!`. -/
theorem five_le_index {Γ : Type*} [Group Γ] [Finite Γ] [IsSimpleGroup Γ]
    (hΓ : 24 < Nat.card Γ) {H : Subgroup Γ} (hH : H ≠ ⊤) : 5 ≤ H.index := by
  by_contra hlt
  have hcore : H.normalCore = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore with e | e
    · exact e
    · exact absurd (top_le_iff.1 (e ▸ H.normalCore_le)) hH
  have hinj : Function.Injective (MulAction.toPermHom Γ (Γ ⧸ H)) := by
    rw [← MonoidHom.ker_eq_bot_iff, ← Subgroup.normalCore_eq_ker, hcore]
  have hc := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_perm] at hc
  have h4 : (Nat.card (Γ ⧸ H)).factorial ≤ 24 :=
    (Nat.factorial_le (show Nat.card (Γ ⧸ H) ≤ 4 by rw [← Subgroup.index]; omega)).trans
      (by decide)
  omega

/-- `|A₅| = 60`, as `Nat.card`. -/
theorem natCard_alternatingGroup_five : Nat.card (alternatingGroup (Fin 5)) = 60 := by
  rw [Nat.card_eq_fintype_card, AffineLocal.card_alternatingGroup_five]

/-- Every proper subgroup of `A₅` has index `≥ 5`. -/
theorem five_le_index_alternatingGroup_five {H : Subgroup (alternatingGroup (Fin 5))}
    (hH : H ≠ ⊤) : 5 ≤ H.index :=
  five_le_index (by rw [natCard_alternatingGroup_five]; norm_num) hH

variable {K : Type*} [AddCommGroup K]

local notation "A₅" => alternatingGroup (Fin 5)

/-- Over `A₅`, if `G × 1 ⊄ S`, then `[G × 1 : S ∩ (G × 1)] ≥ 5`. -/
theorem five_le_relIndex_leftSub {h : A₅ → A₅ → K} (hΛ : ¬ leftSub A₅ ≤ stab h) :
    5 ≤ (stab h).relIndex (leftSub A₅) := by
  have : IsSimpleGroup A₅ᵐᵒᵖ := (MulEquiv.inv' A₅).symm.isSimpleGroup
  have : Finite A₅ᵐᵒᵖ := Finite.of_equiv A₅ MulOpposite.opEquiv
  rw [leftSub, ← Subgroup.index_comap]
  refine five_le_index ?_ fun htop => hΛ ?_
  · rw [Nat.card_congr MulOpposite.opEquiv.symm, natCard_alternatingGroup_five]
    norm_num
  · rw [← Subgroup.relIndex_eq_one, leftSub, ← Subgroup.index_comap, htop, Subgroup.index_top]

/-- Over `A₅`, if `1 × G ⊄ S`, then `[1 × G : S ∩ (1 × G)] ≥ 5`. -/
theorem five_le_relIndex_rightSub {h : A₅ → A₅ → K} (hΛ : ¬ rightSub A₅ ≤ stab h) :
    5 ≤ (stab h).relIndex (rightSub A₅) := by
  rw [rightSub, ← Subgroup.index_comap]
  refine five_le_index_alternatingGroup_five fun htop => hΛ ?_
  rw [← Subgroup.relIndex_eq_one, rightSub, ← Subgroup.index_comap, htop, Subgroup.index_top]

/-- Over `A₅`, for anchored `h ≠ 0` and every `Λ` containing `G × 1` or `1 × G`,
`[Λ : S ∩ Λ] ≥ 5`. -/
theorem five_le_relIndex {h : A₅ → A₅ → K} (ha : Anchored h) (hh : h ≠ 0)
    {Λ : Subgroup (A₅ᵐᵒᵖ × A₅)} (hΛ : leftSub A₅ ≤ Λ ∨ rightSub A₅ ≤ Λ) :
    5 ≤ (stab h).relIndex Λ := by
  have : Finite A₅ᵐᵒᵖ := Finite.of_equiv A₅ MulOpposite.opEquiv
  have h0 : (stab h).relIndex Λ ≠ 0 := Subgroup.index_ne_zero_of_finite
  rcases hΛ with hΛ | hΛ
  · exact (five_le_relIndex_leftSub
      (not_leftSub_le_stab alternatingGroup_five_noHom ha hh)).trans
      (Subgroup.relIndex_le_of_le_right hΛ h0)
  · exact (five_le_relIndex_rightSub
      (not_rightSub_le_stab alternatingGroup_five_noHom ha hh)).trans
      (Subgroup.relIndex_le_of_le_right hΛ h0)

/-- **Class lemma (K) over `A₅`, density `1/5`.** For every abelian group `K`, anchored
`h : A₅ → A₅ → K` with `h ≠ 0`, every `X₀` and every `Λ` containing `G × 1` or `1 × G`,
`5 |Sep| ≤ |Λ|`. -/
theorem five_mul_ncard_sepSet_le {h : A₅ → A₅ → K} (ha : Anchored h) (hh : h ≠ 0)
    (X₀ : A₅ → A₅ → K) {Λ : Subgroup (A₅ᵐᵒᵖ × A₅)} (hΛ : leftSub A₅ ≤ Λ ∨ rightSub A₅ ≤ Λ) :
    5 * (sepSet X₀ h Λ).ncard ≤ Nat.card Λ := by
  have h5 := five_le_relIndex ha hh hΛ
  have := ncard_sepSet_mul_relIndex_le X₀ h Λ
  nlinarith

/-- The case `Λ = G × 1` over `A₅`: `5 |{λ ∈ A₅ | X₀ + h(·, λ ·) separable}| ≤ 60`. -/
theorem five_mul_ncard_left_le {h : A₅ → A₅ → K} (ha : Anchored h) (hh : h ≠ 0)
    (X₀ : A₅ → A₅ → K) :
    5 * {α : A₅ | Separable fun s d => X₀ s d + h s (α * d)}.ncard ≤ 60 := by
  have := mul_ncard_left_le (X₀ := X₀) (five_le_relIndex ha hh (Or.inl le_rfl))
  rwa [natCard_alternatingGroup_five] at this

/-- The case `Λ = 1 × G` over `A₅`: `5 |{ρ ∈ A₅ | X₀ + h(·, · ρ) separable}| ≤ 60`. -/
theorem five_mul_ncard_right_le {h : A₅ → A₅ → K} (ha : Anchored h) (hh : h ≠ 0)
    (X₀ : A₅ → A₅ → K) :
    5 * {ρ : A₅ | Separable fun s d => X₀ s d + h s (d * ρ)}.ncard ≤ 60 := by
  have := mul_ncard_right_le (X₀ := X₀) (five_le_relIndex ha hh (Or.inr le_rfl))
  rwa [natCard_alternatingGroup_five] at this

/-- **The case `Λ = G × G` over `A₅`:**
`5 |{(λ, ρ) ∈ A₅ × A₅ | X₀ + h(·, λ · ρ) separable}| ≤ 60² = 3600`. -/
theorem five_mul_ncard_top_le {h : A₅ → A₅ → K} (ha : Anchored h) (hh : h ≠ 0)
    (X₀ : A₅ → A₅ → K) :
    5 * {q : A₅ × A₅ | Separable fun s d => X₀ s d + h s (q.1 * d * q.2)}.ncard ≤ 3600 := by
  have := mul_ncard_top_le (X₀ := X₀) (five_le_relIndex ha hh (Or.inl le_top))
  rwa [natCard_alternatingGroup_five] at this

end A5

end MatchingLocal
