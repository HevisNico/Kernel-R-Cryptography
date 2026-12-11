import SelfReduction

/-! # Designed `A₅` hosts: gadgets, reading, the repaired padding and a counting bound

Formalises the finite and structural facts behind designed hosts over `A₅`, the hosts built so
that the erased bit of `SelfReduction.lean` carries a satisfiability question. Part 1 is the
centraliser gadget: in any group, four three-variable product lines with right-hand sides `1` and
`g` cut out exactly the centraliser of `g`. Part 2 imposes constants: on `A₅` the centralisers of
`(0 1 2)` and `(0 1 2 3 4)` meet in `1`, so eight lines force a variable to `1`; given such a
variable `E`, the two lines `(E, p, q) = 1`, `(v, p, q) = c` force `v = c`, and the two lines
`(v, p, q) = 1`, `(v', p, q) = 1` force `v = v'`. Part 3 is the Boolean domain gadget: twelve
lines over `A₅` cut out `{1, (2 3 4)}`. Part 4 is the reading: the direct read of `z`, and a
commutator read that works in both conventions for the product of permutations. Part 5 is the
repaired four-copy padding: the erased line is kept in copy `0` only, and copies `1, 2, 3` carry
in its place a line whose value is known on every solution. Part 6 is the counting bound for a
decoder that sees only the answers.

Setting. `G` is a group; a line `(a, b, c) = g` is the equation `a b c = g`.
`CentLines g v v' y₁ w₁ y₂ w₂` is the conjunction of the four lines `(v, y₁, w₁) = 1`,
`(v', y₁, w₁) = g`, `(y₂, w₂, v) = 1`, `(y₂, w₂, v') = g`, and `CentGadget g v` is its projection
on `v`. `InDomain a y k v`: `v` commutes with `a` and `v y v⁻¹ y⁻¹` commutes with `k`.
`DomainGadget a y k v` is the primitive positive formula with the lines `(v, y, r) = 1`,
`(t, v, r) = 1` (so `t = v y v⁻¹`), `(p, q, t) = 1`, `(p, q, s) = y⁻¹` (so `s = t y⁻¹`) and the
two centraliser gadgets `CentGadget a v`, `CentGadget k s`: twelve lines, fifteen auxiliary
variables. On `A₅` (`WordGauge.A5`, product `(σ τ)(i) = σ(τ(i))`, cycles as in
`SelfReduction.lean`): `zRead = (2 3 4)`, `yRead = (0 1 2)`, `alpha5 = (0 1 2 3 4)`,
`c023 = (0 2 3)`, `yDom = (0 3 1 2 4)`, `yComm = (1 2)(3 4)` (one-line `[0, 2, 1, 4, 3]`),
`p1324 = (1 3)(2 4)`, `p1423 = (1 4)(2 3)`. The opposite convention, `σ` applied first, is the
group `A5ᵐᵒᵖ`, read through `unop`, as in `SelfReduction.lean`.
Part 5: `Eqn`, `Eqn.Holds`, `Solves`, `PadVar`, `pad`, `padExt` are those of
`SelfReduction.lean`. `lineLetter e s = s(a) s(b) s(c)` is the letter read on the line `e`;
`eraseLine T j` is the system `T` without its line `j`; `swapLine e` is the line `(x, y, z) = 1`
for `e = (x, z, y)`. `padRep S w j r` is `pad` of the system `S` with its line `j` replaced by
`r`, except at the index `(0, j)`, which carries the copy `0` of the original line `j`: copy `0`
holds the erased line, copies `1, 2, 3` hold `r` in its place, and the four lines `w_k A B = 1`
are kept. Part 6: `f : (Fin v → Bool) → (Fin t → Bool)` maps an assignment to its answers.

Main results
1. The centraliser gadget, in any group. `centLines_forces`: on every solution
   `v' = g v = v g`; `centLines_witness`: if `v` commutes with `g`, then
   `(v', y₁, w₁, y₂, w₂) = (v g, v⁻¹, 1, v⁻¹, 1)` is a solution; **`centGadget_iff`**:
   `CentGadget g v ↔ Commute g v`; `centGadget_iff_mem`: `↔ v ∈ Subgroup.centralizer {g}`.
2. Constants. `commute_yRead_alpha5_iff` (by `decide`): `v ∈ A₅` commutes with `(0 1 2)` and
   `(0 1 2 3 4)` iff `v = 1`; **`centralizer_inf_eq_bot`**; **`oneGadget_iff`**: the eight lines of
   `CentGadget yRead v ∧ CentGadget alpha5 v` hold iff `v = 1`; **`constGadget_iff`** (any group):
   if `E = 1`, then `(∃ p q, E p q = 1 ∧ v p q = c) ↔ v = c`, witness `p = q = 1`;
   `eqGadget_iff`: `(∃ p q, v p q = 1 ∧ v' p q = 1) ↔ v = v'`, witness `p = 1`, `q = v⁻¹`.
3. The domain gadget. `domainLines_forces`: `t = v y v⁻¹` and `s = t y⁻¹`;
   **`domainGadget_iff`** (any group): `DomainGadget a y k v ↔ InDomain a y k v`;
   `inDomain_a5` (by `decide`); **`domainGadget_a5`**, `setOf_domainGadget_a5`: over `A₅`, with
   `a = (2 3 4)`, `y = (0 1 2)`, `k = (0 2 3)`, the gadget cuts out exactly `{1, (2 3 4)}`.
   The opposite convention: `inDomain_op` (the commutator becomes `y⁻¹ v⁻¹ y v`);
   **`domainGadget_op_a5`**: there the same gadget cuts out `{1}` only;
   `domainGadget_uniform`, `domainGadget_op_uniform`: with `y = (0 3 1 2 4)` and
   `k = (0 1 2 3 4)` it cuts out `{1, (2 3 4)}` in both conventions.
4. Reading. `directRead_letter`: the letter of the line `(z, e', e'')` with `e' = e'' = 1` is `z`
   in both conventions; `rankA5_direct`, **`bitA5_directRead`**: for `z = 1, (2 3 4)` the ranks
   are `0, 1` and the bits `0, 1`, in both conventions. `ofFn_designed` (one-line notations);
   `readLetter_yComm_zRead`: in Lean's convention the letter `z⁻¹ y⁻¹ z y` for `y = (1 2)(3 4)`,
   `z = (2 3 4)` is `(1 3)(2 4)`; `readLetter_op_yComm_zRead`: in the opposite convention it is
   `(1 4)(2 3)`; `rankA5_designed`, `bitA5_designed`: ranks `8, 11`, bits `1, 1`;
   **`bitA5_readLetter_yComm`**, **`bitA5_readLetter_yComm_op`**: for `z ∈ {1, (2 3 4)}` and `x`
   the unique solution of `x y z = 1`, `b(x z y) = [z = (2 3 4)]` in both conventions;
   `readLetter_yComm_ne`: the two letters differ in both conventions; `yRead_op_fails`: with
   `y = (0 1 2)` the opposite convention gives the letter `(0 3 2)`, whose bit is that of `1`.
5. The repaired padding. `padRep_erased`, `holds_padRep_inl_ne`, `holds_padRep_inl_self`,
   `holds_padRep_inr`: the lines of `padRep`; `padRep_forces`: every solution of
   `padRep S w j r` without its line `(0, j)` has `w₀ = w₁ = w₂ = w₃`; `restrict_padRep`: each
   copy of such a solution solves `S` without `j`;
   `padExt_padRep`: if `r` holds on every solution of `S` without `j`, each such solution extends
   (copy the values, `A = 1`, `B = s(w)⁻¹`); **`image_restrict_padRep`**: the restrictions to
   copy `0` of the solutions of `padRep S w j r` without `(0, j)` are exactly the solutions of `S`
   without `j`; **`letters_padRep`**: the letters read on the erased line are the same;
   `swapLine_scope`: the repaired line has the variables of the erased line, permuted;
   `holds_swapLine`, **`image_restrict_padSwap`**, **`letters_padSwap`**: the case
   `r = swapLine (S j)`, when `S` contains the visible line `(x, y, z) = 1`.
6. Counting. `card_le_mul_of_fibres`; **`two_pow_le_of_fibres`**: if the fibres of `f` have at
   most `L` elements, then `2^v ≤ L · 2^t`; `le_add_log_of_fibres`: `v ≤ t + ⌊log₂ L⌋`;
   `two_pow_le_of_decoder`: the same for a list decoder, `|D y| ≤ L` and `x ∈ D (f x)`.

Remarks
- **Conventions.** The direct read and the commutator read with `y = (1 2)(3 4)` read `z` in both
  conventions. The domain gadget with `y = (0 1 2)`, `k = (0 2 3)` is a gadget of Lean's
  convention only: in the opposite convention it forces `v = 1`, so the Boolean variable loses the
  value `(2 3 4)`, a failure of the same kind as the reading with `y = (0 1 2)`. The pair
  `y = (0 3 1 2 4)`, `k = (0 1 2 3 4)` works in both conventions.
- **Constants are right-hand sides.** The gadgets take `g`, `c` and `y⁻¹` as right-hand sides and
  `y`, in the line `(v, y, r) = 1`, as a constant. In a host `y` is a variable, forced to its value
  by `constGadget_iff` from a variable forced to `1` by `oneGadget_iff`.
- **The repair of the padding.** In the host every variable is padded after the separation of
  occurrences, so on a solution the four copies of every variable agree. If the copies `1, 2, 3`
  kept the erased line with a fixed right-hand side, they would impose that value on the letter
  `x z y` of copy `0`; if they dropped it, the four copies would not have the same degrees. The
  line `(x, y, z) = 1` has the variables of `(x, z, y)` (`swapLine_scope`) and holds on every
  solution (`holds_swapLine`), so neither happens.
- Not formalised: the regularity and simplicity counts of the padded host (all degrees `4`, three
  distinct variables per line, distinct supports); the separation of occurrences (here the copies
  of an occurrence are one variable, so in copies `1, 2, 3` the repaired line duplicates the copy
  of the visible line, whereas after separation its support is new); the gadget for the guarded
  clause; the compilation of a formula into a host and the reduction itself; the decoding
  parameters (codes, capacity).

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only; the
finite checks on `A₅` are by `decide` and `decide +kernel`, each over at most `60` elements.
-/

namespace DesignedGadgets

open Equiv MulOpposite WordGauge SelfReduction

/-! ## Part 1. The centraliser gadget -/

section Centraliser

variable {G : Type*} [Group G]

/-- The four lines `(v, y₁, w₁) = 1`, `(v', y₁, w₁) = g`, `(y₂, w₂, v) = 1`,
`(y₂, w₂, v') = g`. -/
def CentLines (g v v' y₁ w₁ y₂ w₂ : G) : Prop :=
  v * y₁ * w₁ = 1 ∧ v' * y₁ * w₁ = g ∧ y₂ * w₂ * v = 1 ∧ y₂ * w₂ * v' = g

/-- The centraliser gadget: the four lines, projected on `v`. -/
def CentGadget (g v : G) : Prop := ∃ v' y₁ w₁ y₂ w₂ : G, CentLines g v v' y₁ w₁ y₂ w₂

/-- On every solution of the four lines, `v' = g v = v g`. -/
theorem centLines_forces {g v v' y₁ w₁ y₂ w₂ : G} (h : CentLines g v v' y₁ w₁ y₂ w₂) :
    v' = g * v ∧ v' = v * g := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  rw [mul_assoc] at h₁ h₂
  rw [eq_inv_of_mul_eq_one_right h₁] at h₂
  rw [eq_inv_of_mul_eq_one_left h₃] at h₄
  exact ⟨mul_inv_eq_iff_eq_mul.mp h₂, inv_mul_eq_iff_eq_mul.mp h₄⟩

/-- The witness: if `v` commutes with `g`, then `(v g, v⁻¹, 1, v⁻¹, 1)` solves the lines. -/
theorem centLines_witness {g v : G} (h : Commute g v) : CentLines g v (v * g) v⁻¹ 1 v⁻¹ 1 := by
  refine ⟨by group, ?_, by group, by group⟩
  rw [← h.eq]
  group

/-- **The centraliser gadget** defines the centraliser: `CentGadget g v ↔ Commute g v`. -/
theorem centGadget_iff {g v : G} : CentGadget g v ↔ Commute g v := by
  constructor
  · rintro ⟨v', y₁, w₁, y₂, w₂, h⟩
    obtain ⟨h₁, h₂⟩ := centLines_forces h
    exact h₁.symm.trans h₂
  · intro h
    exact ⟨_, _, _, _, _, centLines_witness h⟩

/-- The same, with Mathlib's centraliser. -/
theorem centGadget_iff_mem {g v : G} : CentGadget g v ↔ v ∈ Subgroup.centralizer {g} := by
  rw [centGadget_iff, Subgroup.mem_centralizer_singleton_iff, eq_comm]
  rfl

end Centraliser

/-! ## Part 2. Constants -/

section Constants

variable {G : Type*} [Group G]

/-- **The constant gadget.** If `E = 1`, the lines `(E, p, q) = 1` and `(v, p, q) = c` force
`v = c`; the witness is `p = q = 1`. -/
theorem constGadget_iff {E v c : G} (hE : E = 1) :
    (∃ p q : G, E * p * q = 1 ∧ v * p * q = c) ↔ v = c := by
  constructor
  · rintro ⟨p, q, h₁, h₂⟩
    rw [hE, one_mul] at h₁
    rwa [mul_assoc, h₁, mul_one] at h₂
  · rintro rfl
    exact ⟨1, 1, by rw [hE, mul_one, mul_one], by rw [mul_one, mul_one]⟩

/-- The equality gadget: the lines `(v, p, q) = 1` and `(v', p, q) = 1` force `v = v'`; the
witness is `p = 1`, `q = v⁻¹`. -/
theorem eqGadget_iff {v v' : G} : (∃ p q : G, v * p * q = 1 ∧ v' * p * q = 1) ↔ v = v' := by
  constructor
  · rintro ⟨p, q, h₁, h₂⟩
    rw [mul_assoc] at h₁ h₂
    rw [eq_inv_of_mul_eq_one_left h₁, eq_inv_of_mul_eq_one_left h₂]
  · rintro rfl
    exact ⟨1, v⁻¹, by group, by group⟩

/-- On `A₅`, `v` commutes with `(0 1 2)` and with `(0 1 2 3 4)` iff `v = 1`. -/
theorem commute_yRead_alpha5_iff :
    ∀ v : A5, (yRead * v = v * yRead ∧ alpha5 * v = v * alpha5) ↔ v = 1 := by
  decide +kernel

/-- **The centralisers of `(0 1 2)` and `(0 1 2 3 4)` in `A₅` meet in `1`.** -/
theorem centralizer_inf_eq_bot :
    Subgroup.centralizer {yRead} ⊓ Subgroup.centralizer {alpha5} = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro v hv
  rw [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff] at hv
  exact (commute_yRead_alpha5_iff v).mp ⟨hv.1.symm, hv.2.symm⟩

/-- **The constant `1`**: the eight lines of the two centraliser gadgets of `(0 1 2)` and
`(0 1 2 3 4)` hold iff `v = 1`. -/
theorem oneGadget_iff (v : A5) : CentGadget yRead v ∧ CentGadget alpha5 v ↔ v = 1 := by
  rw [centGadget_iff, centGadget_iff]
  exact commute_yRead_alpha5_iff v

end Constants

/-! ## Part 3. The Boolean domain gadget -/

section Domain

variable {G : Type*} [Group G]

/-- The domain condition: `v` commutes with `a`, and `v y v⁻¹ y⁻¹` commutes with `k`. -/
def InDomain (a y k v : G) : Prop := Commute a v ∧ Commute k (v * y * v⁻¹ * y⁻¹)

/-- The domain gadget: the lines `(v, y, r) = 1`, `(t, v, r) = 1`, `(p, q, t) = 1`,
`(p, q, s) = y⁻¹`, and the centraliser gadgets of `a` at `v` and of `k` at `s`. -/
def DomainGadget (a y k v : G) : Prop :=
  ∃ r t p q s : G, v * y * r = 1 ∧ t * v * r = 1 ∧ p * q * t = 1 ∧ p * q * s = y⁻¹ ∧
    CentGadget a v ∧ CentGadget k s

/-- The four product lines define `t = v y v⁻¹` and `s = t y⁻¹`. -/
theorem domainLines_forces {y v r t p q s : G} (h₁ : v * y * r = 1) (h₂ : t * v * r = 1)
    (h₃ : p * q * t = 1) (h₄ : p * q * s = y⁻¹) : t = v * y * v⁻¹ ∧ s = t * y⁻¹ := by
  have hr := eq_inv_of_mul_eq_one_right h₁
  have ht : t = v * y * v⁻¹ := by
    rw [hr, mul_assoc] at h₂
    rw [eq_inv_of_mul_eq_one_left h₂]
    group
  rw [eq_inv_of_mul_eq_one_left h₃] at h₄
  exact ⟨ht, inv_mul_eq_iff_eq_mul.mp h₄⟩

/-- **The domain gadget defines the domain condition**, in any group. -/
theorem domainGadget_iff {a y k v : G} : DomainGadget a y k v ↔ InDomain a y k v := by
  constructor
  · rintro ⟨r, t, p, q, s, h₁, h₂, h₃, h₄, ha, hk⟩
    obtain ⟨rfl, rfl⟩ := domainLines_forces h₁ h₂ h₃ h₄
    exact ⟨centGadget_iff.mp ha, centGadget_iff.mp hk⟩
  · rintro ⟨ha, hk⟩
    refine ⟨(v * y)⁻¹, v * y * v⁻¹, 1, (v * y * v⁻¹)⁻¹, v * y * v⁻¹ * y⁻¹, by group, by group,
      by group, by group, centGadget_iff.mpr ha, centGadget_iff.mpr hk⟩

/-- The domain condition in the opposite group: the commutator becomes `y⁻¹ v⁻¹ y v`. -/
theorem inDomain_op (a y k v : G) :
    InDomain (op a) (op y) (op k) (op v) ↔ Commute a v ∧ Commute k (y⁻¹ * v⁻¹ * y * v) := by
  have h : op v * op y * (op v)⁻¹ * (op y)⁻¹ = op (y⁻¹ * v⁻¹ * y * v) := by
    apply unop_injective
    simp only [unop_mul, unop_inv, unop_op, mul_assoc]
  rw [InDomain, h, commute_op, commute_op]

/-- The `3`-cycle `k = (0 2 3)`. -/
def c023 : A5 := ⟨c[0, 2, 3], Perm.mem_alternatingGroup.mpr (by decide)⟩

/-- The `5`-cycle `(0 3 1 2 4)`. -/
def yDom : A5 := ⟨c[0, 3, 1, 2, 4], Perm.mem_alternatingGroup.mpr (by decide)⟩

/-- Over `A₅`, with `a = (2 3 4)`, `y = (0 1 2)`, `k = (0 2 3)`, the domain is `{1, a}`. -/
theorem inDomain_a5 : ∀ v : A5, InDomain zRead yRead c023 v ↔ v = 1 ∨ v = zRead := by
  change ∀ v : A5, (zRead * v = v * zRead ∧
    c023 * (v * yRead * v⁻¹ * yRead⁻¹) = v * yRead * v⁻¹ * yRead⁻¹ * c023) ↔ _
  decide +kernel

/-- **The Boolean domain gadget on `A₅`**: its solutions are `1` and `(2 3 4)`. -/
theorem domainGadget_a5 (v : A5) : DomainGadget zRead yRead c023 v ↔ v = 1 ∨ v = zRead :=
  domainGadget_iff.trans (inDomain_a5 v)

/-- The same, as a set equality. -/
theorem setOf_domainGadget_a5 :
    {v : A5 | DomainGadget zRead yRead c023 v} = {1, zRead} := by
  ext v
  exact domainGadget_a5 v

/-- In the opposite convention the domain condition of `(2 3 4)`, `(0 1 2)`, `(0 2 3)` holds at
`1` only. -/
theorem inDomain_op_a5 :
    ∀ v : A5, InDomain (op zRead) (op yRead) (op c023) (op v) ↔ v = 1 := by
  intro v
  rw [inDomain_op]
  change (zRead * v = v * zRead ∧
    c023 * (yRead⁻¹ * v⁻¹ * yRead * v) = yRead⁻¹ * v⁻¹ * yRead * v * c023) ↔ _
  revert v
  decide +kernel

/-- **The domain gadget fails in the opposite convention**: there it cuts out `{1}` only. -/
theorem domainGadget_op_a5 (w : A5ᵐᵒᵖ) :
    DomainGadget (op zRead) (op yRead) (op c023) w ↔ w = 1 := by
  rw [domainGadget_iff, ← op_unop w, inDomain_op_a5, op_eq_one_iff]

/-- With `y = (0 3 1 2 4)` and `k = (0 1 2 3 4)` the domain is `{1, (2 3 4)}` in both
conventions. -/
theorem inDomain_uniform : ∀ v : A5, (InDomain zRead yDom alpha5 v ↔ v = 1 ∨ v = zRead) ∧
    (InDomain (op zRead) (op yDom) (op alpha5) (op v) ↔ v = 1 ∨ v = zRead) := by
  intro v
  rw [inDomain_op]
  change ((zRead * v = v * zRead ∧
    alpha5 * (v * yDom * v⁻¹ * yDom⁻¹) = v * yDom * v⁻¹ * yDom⁻¹ * alpha5) ↔ _) ∧
    ((zRead * v = v * zRead ∧
    alpha5 * (yDom⁻¹ * v⁻¹ * yDom * v) = yDom⁻¹ * v⁻¹ * yDom * v * alpha5) ↔ _)
  revert v
  decide +kernel

/-- The domain gadget with `y = (0 3 1 2 4)`, `k = (0 1 2 3 4)`, in Lean's convention. -/
theorem domainGadget_uniform (v : A5) :
    DomainGadget zRead yDom alpha5 v ↔ v = 1 ∨ v = zRead :=
  domainGadget_iff.trans (inDomain_uniform v).1

/-- The domain gadget with `y = (0 3 1 2 4)`, `k = (0 1 2 3 4)`, in the opposite convention. -/
theorem domainGadget_op_uniform (w : A5ᵐᵒᵖ) :
    DomainGadget (op zRead) (op yDom) (op alpha5) w ↔ w = 1 ∨ w = op zRead := by
  rw [domainGadget_iff, ← op_unop w, (inDomain_uniform (unop w)).2, op_eq_one_iff, op_inj]

end Domain

/-! ## Part 4. Reading the Boolean variable -/

section Reading

variable {G : Type*} [Group G]

/-- **The direct read**: the letter of the line `(z, e', e'')` with `e' = e'' = 1` is `z`, in
both conventions. -/
theorem directRead_letter (z : G) {e₁ e₂ : G} (h₁ : e₁ = 1) (h₂ : e₂ = 1) :
    z * e₁ * e₂ = z ∧ unop (op z * op e₁ * op e₂) = z := by
  subst h₁ h₂
  simp only [mul_one, op_one, unop_op, and_self]

/-- `y = (1 2)(3 4)`, one-line `[0, 2, 1, 4, 3]`. -/
def yComm : A5 := ⟨c[1, 2] * c[3, 4], Perm.mem_alternatingGroup.mpr (by decide)⟩

/-- The double transposition `(1 3)(2 4)`. -/
def p1324 : A5 := ⟨c[1, 3] * c[2, 4], Perm.mem_alternatingGroup.mpr (by decide)⟩

/-- The double transposition `(1 4)(2 3)`. -/
def p1423 : A5 := ⟨c[1, 4] * c[2, 3], Perm.mem_alternatingGroup.mpr (by decide)⟩

/-- The one-line notations of the elements of this file. -/
theorem ofFn_designed :
    List.ofFn (yComm : Perm (Fin 5)) = [0, 2, 1, 4, 3] ∧
    List.ofFn (p1324 : Perm (Fin 5)) = [0, 3, 4, 1, 2] ∧
    List.ofFn (p1423 : Perm (Fin 5)) = [0, 4, 3, 2, 1] ∧
    List.ofFn (c023 : Perm (Fin 5)) = [2, 1, 3, 0, 4] ∧
    List.ofFn (yDom : Perm (Fin 5)) = [3, 2, 4, 1, 0] := by
  decide

/-- The ranks of the letters of the direct read. -/
theorem rankA5_direct : rankA5 1 = 0 ∧ rankA5 zRead = 1 := by
  decide +kernel

/-- The ranks of the letters of the commutator read. -/
theorem rankA5_designed : rankA5 p1324 = 8 ∧ rankA5 p1423 = 11 := by
  decide +kernel

/-- The bits of `(2 3 4)`, `(1 3)(2 4)`, `(1 4)(2 3)`. -/
theorem bitA5_designed : bitA5 zRead = true ∧ bitA5 p1324 = true ∧ bitA5 p1423 = true := by
  decide +kernel

/-- **The direct read on `A₅`**: for `z ∈ {1, (2 3 4)}` the bit of the letter of
`(z, e', e'')`, `e' = e'' = 1`, is `[z = (2 3 4)]` in both conventions. -/
theorem bitA5_directRead {z : A5} (hz : z = 1 ∨ z = zRead) {e₁ e₂ : A5} (h₁ : e₁ = 1)
    (h₂ : e₂ = 1) : bitA5 (z * e₁ * e₂) = decide (z = zRead) ∧
      bitA5 (unop (op z * op e₁ * op e₂)) = decide (z = zRead) := by
  rw [(directRead_letter z h₁ h₂).1, (directRead_letter z h₁ h₂).2, and_self]
  rcases hz with rfl | rfl
  · rw [bitA5_letters.1]
    decide
  · rw [bitA5_designed.1, decide_eq_true rfl]

/-- In Lean's convention the letter for `y = (1 2)(3 4)`, `z = (2 3 4)` is `(1 3)(2 4)`. -/
theorem readLetter_yComm_zRead : readLetter yComm zRead = p1324 := by
  decide

/-- In the opposite convention the letter for `y = (1 2)(3 4)`, `z = (2 3 4)` is `(1 4)(2 3)`. -/
theorem readLetter_op_yComm_zRead : unop (readLetter (op yComm) (op zRead)) = p1423 := by
  rw [unop_readLetter_op]
  decide

/-- **The commutator read in Lean's convention.** For `y = (1 2)(3 4)` and `z ∈ {1, (2 3 4)}`,
the unique solution `x` of `x y z = 1` gives `b(x z y) = [z = (2 3 4)]`. -/
theorem bitA5_readLetter_yComm {z : A5} (hz : z = 1 ∨ z = zRead) {x : A5}
    (hx : x * yComm * z = 1) : bitA5 (x * z * yComm) = decide (z = zRead) := by
  rw [(mul_mul_eq_one_iff x yComm z).mp hx]
  change bitA5 (readLetter yComm z) = _
  rcases hz with rfl | rfl
  · rw [readLetter_one, bitA5_letters.1]
    decide
  · rw [readLetter_yComm_zRead, bitA5_designed.2.1, decide_eq_true rfl]

/-- **The commutator read in the opposite convention.** For `y = (1 2)(3 4)` and
`z ∈ {1, (2 3 4)}`, the unique solution `x` of `x ⋆ y ⋆ z = 1` gives `b(x ⋆ z ⋆ y) = [z = (2 3 4)]`.
-/
theorem bitA5_readLetter_yComm_op {z : A5} (hz : z = 1 ∨ z = zRead) {x : A5ᵐᵒᵖ}
    (hx : x * op yComm * op z = 1) : bitA5 (unop (x * op z * op yComm)) = decide (z = zRead) := by
  rw [(mul_mul_eq_one_iff x (op yComm) (op z)).mp hx]
  change bitA5 (unop (readLetter (op yComm) (op z))) = _
  rcases hz with rfl | rfl
  · rw [op_one, readLetter_one, unop_one, bitA5_letters.1]
    decide
  · rw [readLetter_op_yComm_zRead, bitA5_designed.2.2, decide_eq_true rfl]

/-- The map `z ↦ x z y` is injective on `{1, (2 3 4)}`, in both conventions. -/
theorem readLetter_yComm_ne : readLetter yComm 1 ≠ readLetter yComm zRead ∧
    unop (readLetter (op yComm) (op (1 : A5))) ≠ unop (readLetter (op yComm) (op zRead)) := by
  rw [readLetter_one, op_one, readLetter_one, unop_one, readLetter_yComm_zRead,
    readLetter_op_yComm_zRead]
  decide

/-- **The reading with `y = (0 1 2)` fails in the opposite convention**: the letter for
`z = (2 3 4)` is `(0 3 2)`, and its bit is the bit `0` of the letter `1` for `z = 1`. -/
theorem yRead_op_fails : unop (readLetter (op yRead) (op zRead)) = c032 ∧
    bitA5 (unop (readLetter (op yRead) (op zRead))) =
      bitA5 (unop (readLetter (op yRead) (op (1 : A5)))) :=
  ⟨readLetter_op_zRead, by rw [bitA5_readLetter_op.1, bitA5_readLetter_op.2]⟩

end Reading

/-! ## Part 5. The repaired four-copy padding -/

section Padding

variable {V G ι κ : Type*} [Group G]

/-- The letter read on the line `e` under `s`: the value `s(a) s(b) s(c)` of its left side. -/
def lineLetter (e : Eqn V G) (s : V → G) : G := s (e.scope 0) * s (e.scope 1) * s (e.scope 2)

/-- The system `T` without its line `j`. -/
def eraseLine (T : κ → Eqn V G) (j : κ) : {i // i ≠ j} → Eqn V G := fun i => T i

/-- The repaired line `(x, y, z) = 1` of a line `(x, z, y)`. -/
def swapLine (e : Eqn V G) : Eqn V G := ⟨![e.scope 0, e.scope 2, e.scope 1], 1⟩

/-- A line holds iff its letter is its target. -/
theorem holds_iff_lineLetter (e : Eqn V G) (s : V → G) : e.Holds s ↔ lineLetter e s = e.target :=
  Iff.rfl

theorem solves_eraseLine_iff {T : κ → Eqn V G} {j : κ} {s : V → G} :
    Solves (eraseLine T j) s ↔ ∀ i, i ≠ j → (T i).Holds s :=
  ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.1 i.2⟩

/-- The repaired line has the variables of the erased one, with the last two exchanged. -/
theorem swapLine_scope (e : Eqn V G) : (swapLine e).scope = e.scope ∘ Equiv.swap 1 2 := by
  funext t
  fin_cases t <;> rfl

/-- A copied line holds iff the line holds on the copy. -/
theorem holds_pad_inl (T : ι → Eqn V G) (w : V) (k : Fin 4) (i : ι) (t : PadVar V → G) :
    (pad T w (.inl (k, i))).Holds t ↔ (T i).Holds fun v => t (.copy k v) :=
  Iff.rfl

variable [DecidableEq ι]

/-- **The repaired padding**: the four copies of `S` with the line `j` replaced by `r` and the
four lines `w_k A B = 1`, except that the index `(0, j)` carries the copy `0` of the original
line `j`. -/
def padRep (S : ι → Eqn V G) (w : V) (j : ι) (r : Eqn V G) :
    Fin 4 × ι ⊕ Fin 4 → Eqn (PadVar V) G :=
  Function.update (pad (Function.update S j r) w) (.inl (0, j)) (pad S w (.inl (0, j)))

variable {S : ι → Eqn V G} {w : V} {j : ι} {r : Eqn V G}

/-- The line `(0, j)` is the copy `0` of the erased line. -/
theorem padRep_erased : padRep S w j r (.inl (0, j)) = pad S w (.inl (0, j)) :=
  Function.update_self _ _ _

/-- The letter read on the line `(0, j)` is the letter of the erased line on copy `0`. -/
theorem lineLetter_padRep_erased (t : PadVar V → G) :
    lineLetter (padRep S w j r (.inl (0, j))) t = lineLetter (S j) fun v => t (.copy 0 v) := by
  rw [padRep_erased]
  rfl

/-- Off the line `j`, the lines of `padRep` are the copies of the lines of `S`. -/
theorem holds_padRep_inl_ne {k : Fin 4} {i : ι} (hi : i ≠ j) (t : PadVar V → G) :
    (padRep S w j r (.inl (k, i))).Holds t ↔ (S i).Holds fun v => t (.copy k v) := by
  have hne : (Sum.inl (k, i) : Fin 4 × ι ⊕ Fin 4) ≠ .inl (0, j) :=
    fun h => hi (Prod.ext_iff.mp (Sum.inl_injective h)).2
  rw [padRep, Function.update_of_ne hne, holds_pad_inl, Function.update_of_ne hi]

/-- In the copies `k ≠ 0`, the line `j` is replaced by `r`. -/
theorem holds_padRep_inl_self {k : Fin 4} (hk : k ≠ 0) (t : PadVar V → G) :
    (padRep S w j r (.inl (k, j))).Holds t ↔ r.Holds fun v => t (.copy k v) := by
  have hne : (Sum.inl (k, j) : Fin 4 × ι ⊕ Fin 4) ≠ .inl (0, j) :=
    fun h => hk (Prod.ext_iff.mp (Sum.inl_injective h)).1
  rw [padRep, Function.update_of_ne hne, holds_pad_inl, Function.update_self]

/-- The padding lines `w_k A B = 1` are kept. -/
theorem holds_padRep_inr (k : Fin 4) (t : PadVar V → G) :
    (padRep S w j r (.inr k)).Holds t ↔ t (.copy k w) * t .freshA * t .freshB = 1 := by
  rw [padRep, Function.update_of_ne Sum.inr_ne_inl]
  rfl

/-- **The repaired padding forces the copies of `w` to agree**, without the erased line. -/
theorem padRep_forces {t : PadVar V → G}
    (ht : Solves (eraseLine (padRep S w j r) (.inl (0, j))) t) (k : Fin 4) :
    t (.copy k w) = t (.copy 0 w) := by
  have h : ∀ k : Fin 4, t (.copy k w) = (t .freshA * t .freshB)⁻¹ := fun k => by
    have hk := (holds_padRep_inr k t).mp (ht ⟨.inr k, Sum.inr_ne_inl⟩)
    rw [mul_assoc] at hk
    exact eq_inv_of_mul_eq_one_left hk
  rw [h k, h 0]

/-- **Every solution restricts**: each copy of a solution of `padRep S w j r` without the line
`(0, j)` solves `S` without `j`. -/
theorem restrict_padRep {t : PadVar V → G}
    (ht : Solves (eraseLine (padRep S w j r) (.inl (0, j))) t) (k : Fin 4) :
    Solves (eraseLine S j) fun v => t (.copy k v) := by
  rintro ⟨i, hi⟩
  have hne : (Sum.inl (k, i) : Fin 4 × ι ⊕ Fin 4) ≠ .inl (0, j) :=
    fun h => hi (Prod.ext_iff.mp (Sum.inl_injective h)).2
  exact (holds_padRep_inl_ne hi t).mp (ht ⟨.inl (k, i), hne⟩)

/-- **Every solution extends**: if `r` holds on every solution of `S` without `j`, then copying
the values, with `A = 1` and `B = s(w)⁻¹`, solves `padRep S w j r` without `(0, j)`. -/
theorem padExt_padRep (hr : ∀ s, Solves (eraseLine S j) s → r.Holds s) {s : V → G}
    (hs : Solves (eraseLine S j) s) :
    Solves (eraseLine (padRep S w j r) (.inl (0, j))) (padExt s w) := by
  rintro ⟨(⟨k, i⟩ | k), hki⟩
  · by_cases hi : i = j
    · subst hi
      have hk : k ≠ 0 := fun h => hki (by rw [h])
      exact (holds_padRep_inl_self hk _).mpr (hr s hs)
    · exact (holds_padRep_inl_ne hi _).mpr (hs ⟨i, hi⟩)
  · refine (holds_padRep_inr k _).mpr ?_
    simp only [padExt, mul_one, mul_inv_cancel]

/-- **The restrictions to copy `0` are exactly the solutions of the original system**:
`Sol(padRep S w j r ∖ (0, j))|copy 0 = Sol(S ∖ j)`, when `r` holds on every solution of `S ∖ j`.
-/
theorem image_restrict_padRep (hr : ∀ s, Solves (eraseLine S j) s → r.Holds s) :
    (fun t (v : V) => t (PadVar.copy 0 v)) ''
        {t | Solves (eraseLine (padRep S w j r) (.inl (0, j))) t} =
      {s | Solves (eraseLine S j) s} := by
  ext s
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact restrict_padRep ht 0
  · intro hs
    exact ⟨padExt s w, padExt_padRep hr hs, padExt_restrict s 0⟩

/-- **The letters read on the erased line are preserved.** -/
theorem letters_padRep (hr : ∀ s, Solves (eraseLine S j) s → r.Holds s) :
    {g | ∃ t, Solves (eraseLine (padRep S w j r) (.inl (0, j))) t ∧
        lineLetter (padRep S w j r (.inl (0, j))) t = g} =
      {g | ∃ s, Solves (eraseLine S j) s ∧ lineLetter (S j) s = g} := by
  ext g
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, restrict_padRep ht 0, (lineLetter_padRep_erased t).symm⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨padExt s w, padExt_padRep hr hs, lineLetter_padRep_erased _⟩

omit [DecidableEq ι] in
/-- If `S` contains the visible line `(x, y, z) = 1` of the erased line `(x, z, y)`, the
repaired line holds on every solution of `S` without `j`. -/
theorem holds_swapLine {i₀ : ι} (hi₀ : i₀ ≠ j) (hS : S i₀ = swapLine (S j)) (s : V → G)
    (hs : Solves (eraseLine S j) s) : (swapLine (S j)).Holds s :=
  hS ▸ hs ⟨i₀, hi₀⟩

/-- **The repaired padding of the reading gadget**: copies `1, 2, 3` carry `(x, y, z) = 1` in
place of the erased line `(x, z, y)`; the restrictions to copy `0` are the solutions of `S ∖ j`.
-/
theorem image_restrict_padSwap {i₀ : ι} (hi₀ : i₀ ≠ j) (hS : S i₀ = swapLine (S j)) :
    (fun t (v : V) => t (PadVar.copy 0 v)) ''
        {t | Solves (eraseLine (padRep S w j (swapLine (S j))) (.inl (0, j))) t} =
      {s | Solves (eraseLine S j) s} :=
  image_restrict_padRep (holds_swapLine hi₀ hS)

/-- **The repaired padding of the reading gadget preserves the letters at the port.** -/
theorem letters_padSwap {i₀ : ι} (hi₀ : i₀ ≠ j) (hS : S i₀ = swapLine (S j)) :
    {g | ∃ t, Solves (eraseLine (padRep S w j (swapLine (S j))) (.inl (0, j))) t ∧
        lineLetter (padRep S w j (swapLine (S j)) (.inl (0, j))) t = g} =
      {g | ∃ s, Solves (eraseLine S j) s ∧ lineLetter (S j) s = g} :=
  letters_padRep (holds_swapLine hi₀ hS)

end Padding

/-! ## Part 6. The counting bound -/

section Counting

/-- Fibres of size at most `L` give `|α| ≤ L |β|`. -/
theorem card_le_mul_of_fibres {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) {L : ℕ} (hf : ∀ y, (Finset.univ.filter fun x => f x = y).card ≤ L) :
    Fintype.card α ≤ L * Fintype.card β :=
  Finset.card_le_mul_card_image_of_maps_to (fun _ _ => Finset.mem_univ _) L fun y _ => hf y

/-- **The counting bound**: if every fibre of `f : {0,1}^v → {0,1}^t` has at most `L` elements,
then `2^v ≤ L · 2^t`. -/
theorem two_pow_le_of_fibres {v t L : ℕ} (f : (Fin v → Bool) → (Fin t → Bool))
    (hf : ∀ y, (Finset.univ.filter fun x => f x = y).card ≤ L) : 2 ^ v ≤ L * 2 ^ t := by
  have h := card_le_mul_of_fibres f hf
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h

/-- The logarithmic form: `v ≤ t + ⌊log₂ L⌋`, i.e. `t ≥ v - log₂ L`. -/
theorem le_add_log_of_fibres {v t L : ℕ} (f : (Fin v → Bool) → (Fin t → Bool))
    (hf : ∀ y, (Finset.univ.filter fun x => f x = y).card ≤ L) : v ≤ t + Nat.log 2 L := by
  have h := two_pow_le_of_fibres f hf
  by_cases hvt : v ≤ t
  · omega
  · have e : 2 ^ v = 2 ^ (v - t) * 2 ^ t := by
      rw [← pow_add]
      congr 1
      omega
    rw [e] at h
    have h' := Nat.le_log_of_pow_le (by norm_num) (Nat.le_of_mul_le_mul_right h (by positivity))
    omega

/-- **A decoder that sees only the answers**: if `D y` has at most `L` elements and contains
`x` whenever `y = f x`, then `2^v ≤ L · 2^t`. -/
theorem two_pow_le_of_decoder {v t L : ℕ} (f : (Fin v → Bool) → (Fin t → Bool))
    (D : (Fin t → Bool) → Finset (Fin v → Bool)) (hD : ∀ y, (D y).card ≤ L)
    (hfD : ∀ x, x ∈ D (f x)) : 2 ^ v ≤ L * 2 ^ t := by
  refine two_pow_le_of_fibres f fun y => (Finset.card_le_card fun x hx => ?_).trans (hD y)
  rw [Finset.mem_filter] at hx
  rw [← hx.2]
  exact hfD x

end Counting

end DesignedGadgets
