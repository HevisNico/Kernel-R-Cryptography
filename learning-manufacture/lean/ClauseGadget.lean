import DesignedGadgets

/-! # The guarded clause over `A₅`: 3-SAT clauses as three-variable product lines

Formalises an explicit gadget over `A₅` that compiles a 3-SAT clause, guarded by a presence bit,
into seven three-variable product lines, and the composition of such gadgets into a host `H_N`
whose solutions project onto the satisfying assignments of a formula on `N` variables. Part 1
holds in every group: the two lines `(p, q, x) = g`, `(y, p, q) = h` define `y = h x g⁻¹`; the
two lines `(p, A, q) = g`, `(p, B, q) = h` define "`B A⁻¹` is conjugate to `h g⁻¹`"; so the seven
lines of the guarded clause define `(x₁ c x₂ c)⁻¹ k x₃⁻¹ ∈ cl(w) cl(a)`. Part 2 holds the finite
facts on `A₅`: `3A · 3A = A₅`, `2A · 3A = A₅ ∖ {1}`, the Boolean domain, and the injectivity of
the clause product on `{1, a}³`. Part 3 combines them: the guarded clause is solvable iff the
clause is absent or `x` is not its falsifying assignment. Part 4 is the opposite convention for
the product of permutations, Part 5 the six-line Boolean domain, Part 6 the composition of
gadgets with disjoint auxiliaries and the host.

Setting. `G` is a group; a line `(u, v, w) = g` is the equation `u v w = g`. On `A₅`
(`WordGauge.A5`, product `(σ τ)(i) = σ(τ(i))`, cycles as in `SelfReduction.lean`): the Boolean
letter `a = zRead = (2 3 4)`, with `enc a : false ↦ 1, true ↦ a`; the separating constant
`c = yRead = (0 1 2)`; the right-hand sides `g₀ = (2 3 4)` (clause absent) and
`g₁ = gPres = (0 1)(2 3)` (clause present); `mk5 σ` is the even permutation `σ` in `A₅`.
`clauseProd c x = x₀ c x₁ c x₂` is the clause product `P(x) = x₁ c x₂ c x₃`, indices from `0`;
for the assignment `x* ∈ {1, a}³` that falsifies a clause, `k = P(x*)`.
`ClauseLines a c k w x₁ x₂ x₃ p₁ q₁ y₂ s p₂ q₂ B p₃ q₃` is the conjunction of the seven lines
`(p₁, q₁, x₂) = c⁻¹`, `(y₂, p₁, q₁) = c`, `(x₁, y₂, s) = k`, `(p₂, x₃, q₂) = 1`,
`(p₂, B, q₂) = a`, `(p₃, B, q₃) = 1`, `(p₃, s, q₃) = w` (the presence line), and
`GuardedClause a c k w x₁ x₂ x₃` is its projection on `(x₁, x₂, x₃)`. `InClassProd g a z`:
`z = m n` with `m` conjugate to `g` and `n` conjugate to `a`. `DomLines a E v v' y₁ w₁ y₂ w₂ p q`
is the six lines `CentLines a v v' y₁ w₁ y₂ w₂`, `(p, E, q) = 1`, `(p, v', q) = a`, and
`DomGadget a E v` its projection on `(E, v)`. A `Kit G` is a choice of `a, c, g₀, g₁, e₁, e₂` in
`G` with the finite facts the gadgets need; `kitA5` is the data above with `e₁ = (0 1 2)`,
`e₂ = (0 1 2 3 4)`, and `kitA5op` the same elements in `A5ᵐᵒᵖ`, the opposite convention (`σ`
applied first), read through `unop` as in `SelfReduction.lean`.
Part 6: a gadget is a system `S : ι → Eqn (V ⊕ A) G` (`Eqn`, `Solves` of `SelfReduction.lean`)
on main variables `V` and auxiliaries `A`, and `Proj S x` says that the assignment `x` of `V`
extends to a solution. `sysUnion` and `sysAppend` are the unions of gadgets with disjoint
auxiliaries, `renameMain f S` renames the main variables, and `centSys`, `domSys`, `clauseSys`
are the gadgets above as systems. A slot `C : Clause N` is a triple of variable indices and a
falsifying pattern in `{0, 1}³`; `ClauseSat C b`: `(b(C₁ 0), b(C₁ 1), b(C₁ 2)) ≠ C₂`. A formula
is a family of slots `cl : κ → Clause N` with presence bits `u : κ → Bool`, and
`FormulaSat cl u b` says that `b` satisfies every present clause. `hostSys K cl u` is the host
`H_N`: the constant gadget on `E` (`none`), the domain gadget on each `(X_i, E)` (`X_i = some i`)
and one guarded clause per slot, whose presence line has `w = g₁` if the clause is present and
`w = g₀` otherwise; a unit clause on `X` is the guarded clause with `x₁ = x₂ = x₃ = X`.

Main results
1. Group lemmas. **`transLines_iff`**: `(∃ p q, p q x = g ∧ y p q = h) ↔ y = h x g⁻¹`, witness
   `p = g x⁻¹`, `q = 1`; `conjLines_witness`, **`conjLines_iff`**:
   `(∃ p q, p A q = g ∧ p B q = h) ↔ IsConj (h g⁻¹) (B A⁻¹)`, witness `p = t⁻¹`, `q = A⁻¹ t g`;
   `inClassProd_of`, `InClassProd.conj`, `inClassProd_conj_iff` (conjugation invariance),
   `not_inClassProd_one` (orders `2` and `3`), `inClassProd_swap`, `isConj_op`,
   `inClassProd_op`; `guardLines_iff`: the four guard lines define `s x⁻¹ ∈ cl(w) cl(a)`;
   `clauseLines_witness` (the explicit extension), **`guardedClause_iff`**: the seven lines are
   solvable iff `(x₁ c x₂ c)⁻¹ k x₃⁻¹ ∈ cl(w) cl(a)`; `clauseDefect_eq_one_iff`;
   **`domGadget_iff`**: the six domain lines define `Commute a v ∧ IsConj a (a v E⁻¹)`;
   `domainCond_op`.
2. Finite facts on `A₅`. `alpha5_sq`; `exists_conj_rep` (by `decide +kernel`): every element is
   conjugate to one of `1`, `(0 1)(2 3)`, `(0 1 2)`, `(0 1 2 3 4)`, `(0 2 4 1 3)`;
   `inClassProd_zRead_reps`, `inClassProd_gPres_reps`: the nine witnesses, one per class;
   **`inClassProd_zRead`**: `3A · 3A = A₅`; `orders_a5`; **`inClassProd_gPres_iff`**:
   `2A · 3A = A₅ ∖ {1}`; `commute_zRead_iff`, **`domain_a5`**: `v ∈ C(a) ∧ a v ∼ a ↔ v ∈ {1, a}`;
   **`clauseProd_inj_a5`**: `P` is injective on `{1, a}³`; `clauseProd_values`: the eight `k`.
3. The guarded clause. `Kit.g₁_ne_g₀`, `Kit.guardedClause_iff'`, **`guardedClause_a5'`**: on
   `A₅`, for `w ∈ {g₀, g₁}` and any `x₁, x₂, x₃, k`, the seven lines are solvable iff
   `w = g₀ ∨ k ≠ x₁ c x₂ c x₃`; `Kit.guardedClause_iff`, **`guardedClause_a5`**: for
   `x, x* ∈ {1, a}³` and `k = P(x*)`, iff `w = g₀ ∨ x ≠ x*`; `guardedClause_unit_a5`: the unit
   clause; `Kit.guardedClause_cond_iff`: with a presence bit; `Kit.domGadget_iff`,
   `Kit.oneGadget_iff`.
4. The opposite convention. `enc_op`, `clauseProd_op`, `kitA5op`; **`guardedClause_op`**: over
   `A5ᵐᵒᵖ` the same lines with `k = x*₃ c x*₂ c x*₁` are solvable iff `w = g₀ ∨ x ≠ x*`.
5. The six-line domain. **`domGadget_a5`**: with `E = 1` the six lines cut out `{1, (2 3 4)}`;
   **`domGadget_op_a5`**: the same set in the opposite convention.
6. Composition and the host. `holds_renameEqn`, `proj_renameMain`; **`proj_sysUnion`**: the
   projection of a union of gadgets with disjoint auxiliaries is the intersection of their
   projections; `proj_sysAppend`; `proj_centSys`, `proj_domSys`, `proj_clauseSys`,
   `proj_clauseSys_a5`; `proj_hostSys`; **`hostSys_iff`**, `image_hostSys`: for every family of
   slots and every choice of present clauses, the solutions of `H_N` project on `(X_i)` exactly
   onto the encodings `0 ↦ 1`, `1 ↦ a` of the satisfying assignments; **`hostA5_iff`**,
   **`hostA5op_iff`**: on `A₅`, in both conventions; `fullHostA5_iff`: one guarded clause per
   slot of `Fin N³ × {0, 1}³`; `textHostA5_iff`: the host of the text, with the eight patterns
   on each triple `i₀ < i₁ < i₂` and two unit clauses per variable; `clauseSat_unit`;
   `card_hostLine`, `card_hostVar`: `7 |κ| + 6N + 8` lines and `9 |κ| + 8N + 11` variables.

Remarks
- **Why these pieces.** The guard needs a presence line in both cases, with a class `cl(w)` that
  covers the eight values in one case and avoids one in the other: `cl(g₀) cl(a)` is `A₅` and
  `cl(g₁) cl(a)` misses exactly `1`, so an absent clause imposes nothing and a present one says
  `s ≠ x₃`, that is `P(x) ≠ k`. The constant `c` separates the letters: the elements of `⟨a⟩`
  commute, so without it `P` would not be injective on `{1, a}³`.
- **Conventions.** The group lemmas hold in every group, so the opposite convention is the group
  `A5ᵐᵒᵖ`: the clause product becomes `x₃ c x₂ c x₁`, still injective, the class products are the
  same sets, and the domain condition does not see the order of `a` and `v`, which commute.
- **Slots.** `hostSys` accepts any family of slots, repeated indices included: the three main
  variables of a guarded clause sit on three different lines. With `TextSlot N` it is the host of
  the text, with `8 C(N, 3) + 2N` guarded clauses, hence `56 C(N, 3) + 20N + 8` lines. A clause
  on three distinct variables is the slot of its sorted triple, with the pattern permuted.
- Not formalised: the simplicity of `H_N` (three distinct variables per line, distinct supports);
  the count `|TextSlot N| = 8 C(N, 3) + 2N`, hence the line count; the non-uniform Cook–Levin
  reduction to 3-SAT with presence bits, and the reduction of satisfiability to the erased bit.
  The gadget is specific to `A₅`: it uses `2A · 3A = A₅ ∖ {1}`.

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only; the
finite checks on `A₅` are by `decide` and `decide +kernel`, each over at most `60 × 60` cases.
-/

namespace ClauseGadget

open Equiv MulOpposite WordGauge SelfReduction DesignedGadgets

/-! ## Part 1. Group lemmas -/

section Group

variable {G : Type*} [Group G]

/-- **The transfer gadget**: the lines `(p, q, x) = g` and `(y, p, q) = h` hold for some `p, q`
iff `y = h x g⁻¹`; the witness is `p = g x⁻¹`, `q = 1`. -/
theorem transLines_iff {x y g h : G} :
    (∃ p q : G, p * q * x = g ∧ y * p * q = h) ↔ y = h * x * g⁻¹ := by
  constructor
  · rintro ⟨p, q, h₁, h₂⟩
    rw [← h₁, ← h₂]
    group
  · rintro rfl
    exact ⟨g * x⁻¹, 1, by group, by group⟩

/-- The witness of the conjugation gadget: if `B A⁻¹ = t (h g⁻¹) t⁻¹`, then `p = t⁻¹` and
`q = A⁻¹ t g` solve `(p, A, q) = g` and `(p, B, q) = h`. -/
theorem conjLines_witness {A B g h t : G} (ht : t * (h * g⁻¹) * t⁻¹ = B * A⁻¹) :
    t⁻¹ * A * (A⁻¹ * t * g) = g ∧ t⁻¹ * B * (A⁻¹ * t * g) = h := by
  refine ⟨by group, ?_⟩
  calc t⁻¹ * B * (A⁻¹ * t * g) = t⁻¹ * (B * A⁻¹) * t * g := by group
    _ = h := by rw [← ht]; group

/-- **The conjugation gadget**: the lines `(p, A, q) = g` and `(p, B, q) = h` hold for some
`p, q` iff `B A⁻¹` is conjugate to `h g⁻¹`. -/
theorem conjLines_iff {A B g h : G} :
    (∃ p q : G, p * A * q = g ∧ p * B * q = h) ↔ IsConj (h * g⁻¹) (B * A⁻¹) := by
  constructor
  · rintro ⟨p, q, h₁, h₂⟩
    refine isConj_iff.2 ⟨p⁻¹, ?_⟩
    rw [← h₁, ← h₂]
    group
  · intro hc
    obtain ⟨t, ht⟩ := isConj_iff.1 hc
    exact ⟨t⁻¹, A⁻¹ * t * g, conjLines_witness ht⟩

/-- `z ∈ cl(g) · cl(a)`: `z = m n` with `m` conjugate to `g` and `n` conjugate to `a`. -/
def InClassProd (g a z : G) : Prop := ∃ m n : G, IsConj g m ∧ IsConj a n ∧ z = m * n

/-- An explicit witness: if `u g u⁻¹ = m`, `v a v⁻¹ = n` and `z = m n`, then
`z ∈ cl(g) cl(a)`. -/
theorem inClassProd_of {g a z : G} (m n u v : G) (hm : u * g * u⁻¹ = m) (hn : v * a * v⁻¹ = n)
    (hz : z = m * n) : InClassProd g a z :=
  ⟨m, n, isConj_iff.2 ⟨u, hm⟩, isConj_iff.2 ⟨v, hn⟩, hz⟩

/-- `cl(g) cl(a)` is closed under conjugation. -/
theorem InClassProd.conj {g a z : G} (h : InClassProd g a z) (u : G) :
    InClassProd g a (u * z * u⁻¹) := by
  obtain ⟨m, n, hm, hn, rfl⟩ := h
  exact ⟨u * m * u⁻¹, u * n * u⁻¹, hm.trans (isConj_iff.2 ⟨u, rfl⟩),
    hn.trans (isConj_iff.2 ⟨u, rfl⟩), by group⟩

/-- Conjugation invariance: `u z u⁻¹ ∈ cl(g) cl(a) ↔ z ∈ cl(g) cl(a)`. -/
theorem inClassProd_conj_iff {g a z : G} (u : G) :
    InClassProd g a (u * z * u⁻¹) ↔ InClassProd g a z := by
  refine ⟨fun h => ?_, fun h => h.conj u⟩
  have e : u⁻¹ * (u * z * u⁻¹) * u⁻¹⁻¹ = z := by group
  simpa only [e] using h.conj u⁻¹

/-- The order obstruction: if `g² = 1`, `a³ = 1` and `g ≠ 1`, then `1 ∉ cl(g) cl(a)`. -/
theorem not_inClassProd_one {g a : G} (hg : g ^ 2 = 1) (ha : a ^ 3 = 1) (hg₁ : g ≠ 1) :
    ¬ InClassProd g a 1 := by
  rintro ⟨m, n, hm, hn, h⟩
  have hm2 := hm.pow 2
  rw [hg, isConj_one_right] at hm2
  have hn3 := hn.pow 3
  rw [ha, isConj_one_right] at hn3
  have hm3 : m ^ 3 = 1 := by
    rw [eq_inv_of_mul_eq_one_left h.symm, inv_pow, hn3, inv_one]
  have hm1 : m = 1 := by
    calc m = m ^ 3 * (m ^ 2)⁻¹ := by group
      _ = 1 := by rw [hm3, hm2, inv_one, one_mul]
  rw [hm1, isConj_one_left] at hm
  exact hg₁ hm

/-- The order of the two factors does not matter. -/
theorem inClassProd_swap {g a z : G} :
    (∃ m n : G, IsConj g m ∧ IsConj a n ∧ z = n * m) ↔ InClassProd g a z := by
  constructor
  · rintro ⟨m, n, hm, hn, rfl⟩
    exact ⟨m, m⁻¹ * n * m, hm, hn.trans (isConj_iff.2 ⟨m⁻¹, by group⟩), by group⟩
  · rintro ⟨m, n, hm, hn, rfl⟩
    exact ⟨m, m * n * m⁻¹, hm, hn.trans (isConj_iff.2 ⟨m, rfl⟩), by group⟩

/-- Conjugacy in the opposite group. -/
theorem isConj_op {x y : G} : IsConj (op x) (op y) ↔ IsConj x y := by
  rw [isConj_iff, isConj_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨(unop c)⁻¹, op_injective ?_⟩
    rw [← hc]
    apply unop_injective
    simp only [unop_op, unop_mul, unop_inv, inv_inv, mul_assoc]
  · rintro ⟨c, rfl⟩
    refine ⟨op c⁻¹, unop_injective ?_⟩
    simp only [unop_op, unop_mul, unop_inv, inv_inv, mul_assoc]

/-- **`cl(g) cl(a)` in the opposite group**: `z ∈ cl(op g) cl(op a)` iff
`unop z ∈ cl(g) cl(a)`. -/
theorem inClassProd_op {g a : G} {z : Gᵐᵒᵖ} :
    InClassProd (op g) (op a) z ↔ InClassProd g a (unop z) := by
  refine Iff.trans ?_ inClassProd_swap
  constructor
  · rintro ⟨m, n, hm, hn, rfl⟩
    refine ⟨unop m, unop n, ?_, ?_, unop_mul m n⟩
    · rwa [← isConj_op, op_unop]
    · rwa [← isConj_op, op_unop]
  · rintro ⟨m, n, hm, hn, h⟩
    refine ⟨op m, op n, isConj_op.2 hm, isConj_op.2 hn, ?_⟩
    rw [← op_unop z, h, op_mul]

/-- **The guard**: the four lines `(p₂, x, q₂) = 1`, `(p₂, B, q₂) = a`, `(p₃, B, q₃) = 1`,
`(p₃, s, q₃) = w` hold for some `p₂, q₂, B, p₃, q₃` iff `s x⁻¹ ∈ cl(w) cl(a)`; the witness is
`B = n x` for `s x⁻¹ = m n`. -/
theorem guardLines_iff {a w x s : G} :
    (∃ p₂ q₂ B p₃ q₃ : G, p₂ * x * q₂ = 1 ∧ p₂ * B * q₂ = a ∧ p₃ * B * q₃ = 1 ∧
      p₃ * s * q₃ = w) ↔ InClassProd w a (s * x⁻¹) := by
  constructor
  · rintro ⟨p₂, q₂, B, p₃, q₃, h₄, h₅, h₆, h₇⟩
    have hn := conjLines_iff.1 ⟨p₂, q₂, h₄, h₅⟩
    have hm := conjLines_iff.1 ⟨p₃, q₃, h₆, h₇⟩
    rw [inv_one, mul_one] at hn hm
    exact ⟨s * B⁻¹, B * x⁻¹, hm, hn, by group⟩
  · rintro ⟨m, n, hm, hn, hz⟩
    obtain ⟨p₂, q₂, h₄, h₅⟩ := conjLines_iff.2 (show IsConj (a * 1⁻¹) (n * x * x⁻¹) by
      rwa [inv_one, mul_one, mul_inv_cancel_right])
    obtain ⟨p₃, q₃, h₆, h₇⟩ := conjLines_iff.2 (show IsConj (w * 1⁻¹) (s * (n * x)⁻¹) by
      rwa [inv_one, mul_one, mul_inv_rev, ← mul_assoc, hz, mul_inv_cancel_right])
    exact ⟨p₂, q₂, n * x, p₃, q₃, h₄, h₅, h₆, h₇⟩

/-- The seven lines of the guarded clause, on the main variables `x₁, x₂, x₃` and the
auxiliaries `p₁, q₁, y₂, s, p₂, q₂, B, p₃, q₃`: `(p₁, q₁, x₂) = c⁻¹`, `(y₂, p₁, q₁) = c`,
`(x₁, y₂, s) = k`, `(p₂, x₃, q₂) = 1`, `(p₂, B, q₂) = a`, `(p₃, B, q₃) = 1`, `(p₃, s, q₃) = w`. -/
def ClauseLines (a c k w x₁ x₂ x₃ p₁ q₁ y₂ s p₂ q₂ B p₃ q₃ : G) : Prop :=
  p₁ * q₁ * x₂ = c⁻¹ ∧ y₂ * p₁ * q₁ = c ∧ x₁ * y₂ * s = k ∧ p₂ * x₃ * q₂ = 1 ∧
    p₂ * B * q₂ = a ∧ p₃ * B * q₃ = 1 ∧ p₃ * s * q₃ = w

/-- The guarded clause: the seven lines, projected on `(x₁, x₂, x₃)`. -/
def GuardedClause (a c k w x₁ x₂ x₃ : G) : Prop :=
  ∃ p₁ q₁ y₂ s p₂ q₂ B p₃ q₃ : G, ClauseLines a c k w x₁ x₂ x₃ p₁ q₁ y₂ s p₂ q₂ B p₃ q₃

/-- **The explicit extension**: if `(x₁ c x₂ c)⁻¹ k x₃⁻¹ = (u w u⁻¹)(v a v⁻¹)`, the seven lines
hold with `p₁ = c⁻¹ x₂⁻¹`, `q₁ = 1`, `y₂ = c x₂ c`, `s = (x₁ c x₂ c)⁻¹ k`, `p₂ = v⁻¹`,
`q₂ = x₃⁻¹ v`, `B = v a v⁻¹ x₃`, `p₃ = u⁻¹`, `q₃ = B⁻¹ u`. -/
theorem clauseLines_witness {a c k w x₁ x₂ x₃ u v : G}
    (h : (x₁ * c * x₂ * c)⁻¹ * k * x₃⁻¹ = u * w * u⁻¹ * (v * a * v⁻¹)) :
    ClauseLines a c k w x₁ x₂ x₃ (c⁻¹ * x₂⁻¹) 1 (c * x₂ * c) ((x₁ * c * x₂ * c)⁻¹ * k) v⁻¹
      (x₃⁻¹ * v) (v * a * v⁻¹ * x₃) u⁻¹ ((v * a * v⁻¹ * x₃)⁻¹ * u) := by
  refine ⟨by group, by group, by group, by group, by group, by group, ?_⟩
  calc u⁻¹ * ((x₁ * c * x₂ * c)⁻¹ * k) * ((v * a * v⁻¹ * x₃)⁻¹ * u)
      = u⁻¹ * ((x₁ * c * x₂ * c)⁻¹ * k * x₃⁻¹) * (v * a * v⁻¹)⁻¹ * u := by group
    _ = w := by rw [h]; group

/-- **The guarded clause in any group**: the seven lines have a solution in the auxiliaries iff
`(x₁ c x₂ c)⁻¹ k x₃⁻¹ ∈ cl(w) cl(a)`. -/
theorem guardedClause_iff {a c k w x₁ x₂ x₃ : G} :
    GuardedClause a c k w x₁ x₂ x₃ ↔ InClassProd w a ((x₁ * c * x₂ * c)⁻¹ * k * x₃⁻¹) := by
  constructor
  · rintro ⟨p₁, q₁, y₂, s, p₂, q₂, B, p₃, q₃, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    have hy : y₂ = c * x₂ * c⁻¹⁻¹ := transLines_iff.1 ⟨p₁, q₁, h₁, h₂⟩
    have hs : s = (x₁ * c * x₂ * c)⁻¹ * k := by
      rw [← h₃, hy]
      group
    rw [← hs]
    exact guardLines_iff.1 ⟨p₂, q₂, B, p₃, q₃, h₄, h₅, h₆, h₇⟩
  · rintro ⟨m, n, hm, hn, hz⟩
    obtain ⟨u, rfl⟩ := isConj_iff.1 hm
    obtain ⟨v, rfl⟩ := isConj_iff.1 hn
    exact ⟨_, _, _, _, _, _, _, _, _, clauseLines_witness hz⟩

/-- The guard tests `s x₃⁻¹ = 1`, i.e. `k = x₁ c x₂ c x₃`. -/
theorem clauseDefect_eq_one_iff {c k x₁ x₂ x₃ : G} :
    (x₁ * c * x₂ * c)⁻¹ * k * x₃⁻¹ = 1 ↔ k = x₁ * c * x₂ * c * x₃ := by
  constructor
  · intro h
    calc k = x₁ * c * x₂ * c * ((x₁ * c * x₂ * c)⁻¹ * k * x₃⁻¹) * x₃ := by group
      _ = x₁ * c * x₂ * c * x₃ := by rw [h, mul_one]
  · rintro rfl
    group

/-- The six lines of the Boolean domain gadget, on the main variables `E`, `v` and the
auxiliaries `v', y₁, w₁, y₂, w₂, p, q`: the four centraliser lines of `a` at `v` (so `v' = a v`)
and the conjugation lines `(p, E, q) = 1`, `(p, v', q) = a`. -/
def DomLines (a E v v' y₁ w₁ y₂ w₂ p q : G) : Prop :=
  CentLines a v v' y₁ w₁ y₂ w₂ ∧ p * E * q = 1 ∧ p * v' * q = a

/-- The Boolean domain gadget: the six lines, projected on `(E, v)`. -/
def DomGadget (a E v : G) : Prop := ∃ v' y₁ w₁ y₂ w₂ p q : G, DomLines a E v v' y₁ w₁ y₂ w₂ p q

/-- **The domain gadget in any group**: `v` commutes with `a` and `a v E⁻¹` is conjugate to
`a`. The witness is that of `centLines_witness` and of `conjLines_witness`. -/
theorem domGadget_iff {a E v : G} : DomGadget a E v ↔ Commute a v ∧ IsConj a (a * v * E⁻¹) := by
  constructor
  · rintro ⟨v', y₁, w₁, y₂, w₂, p, q, hc, h₁, h₂⟩
    obtain ⟨h₃, h₄⟩ := centLines_forces hc
    have h := conjLines_iff.1 ⟨p, q, h₁, h₂⟩
    rw [inv_one, mul_one, h₃] at h
    exact ⟨h₃.symm.trans h₄, h⟩
  · rintro ⟨hc, h⟩
    obtain ⟨p, q, h₁, h₂⟩ := conjLines_iff.2 (show IsConj (a * 1⁻¹) (v * a * E⁻¹) by
      rwa [inv_one, mul_one, ← hc.eq])
    exact ⟨_, _, _, _, _, p, q, centLines_witness hc, h₁, h₂⟩

/-- **The domain condition is convention-free**: `v` commutes with `a`, so `a v = v a`. -/
theorem domainCond_op {a v : G} :
    (Commute (op a) (op v) ∧ IsConj (op a) (op a * op v)) ↔ (Commute a v ∧ IsConj a (a * v)) := by
  rw [commute_op, ← op_mul, isConj_op]
  exact and_congr_right fun hc => by rw [hc.eq]

/-- The Boolean encoding `false ↦ 1`, `true ↦ a`. -/
def enc (a : G) (b : Bool) : G := cond b a 1

/-- The clause product `P(x) = x₀ c x₁ c x₂` (the `x₁ c x₂ c x₃` of the text, indices from `0`). -/
def clauseProd (c : G) (x : Fin 3 → G) : G := x 0 * c * x 1 * c * x 2

/-- A function on `Fin 3` is determined by its three values. -/
theorem fin3_ext {α : Type*} {x y : Fin 3 → α} (h₀ : x 0 = y 0) (h₁ : x 1 = y 1)
    (h₂ : x 2 = y 2) : x = y := by
  funext r
  fin_cases r
  exacts [h₀, h₁, h₂]

end Group

/-! ## Part 2. Finite facts on `A₅` -/

section A5

/-- An even permutation of `Fin 5` as an element of `A₅`; its sign is checked by `decide`. -/
def mk5 (σ : Perm (Fin 5)) (h : Perm.sign σ = 1 := by decide) : A5 :=
  ⟨σ, Perm.mem_alternatingGroup.mpr h⟩

/-- `g₁ = (0 1)(2 3)`, the right-hand side of the presence line of a present clause. -/
def gPres : A5 := mk5 (c[0, 1] * c[2, 3])

/-- The five class representatives `1`, `(0 1)(2 3)`, `(0 1 2)`, `(0 1 2 3 4)`, `(0 2 4 1 3)`. -/
def IsRep (r : A5) : Prop := r = 1 ∨ r = gPres ∨ r = yRead ∨ r = alpha5 ∨ r = alpha5 * alpha5

/-- Being a representative is decidable. -/
instance : DecidablePred IsRep := fun r =>
  inferInstanceAs (Decidable (r = 1 ∨ r = gPres ∨ r = yRead ∨ r = alpha5 ∨ r = alpha5 * alpha5))

/-- `(0 2 4 1 3) = α²`. -/
theorem alpha5_sq : alpha5 * alpha5 = mk5 c[0, 2, 4, 1, 3] := by
  decide

/-- **Every element of `A₅` is conjugate to one of the five representatives.** -/
theorem exists_conj_rep : ∀ z : A5, ∃ u : A5, IsRep (u * z * u⁻¹) := by
  decide +kernel

/-- **The five witnesses of `3A · 3A`**: `1 = (2 3 4)(2 4 3)`, `(0 1)(2 3) = (1 2 3)(0 3 1)`,
`(0 1 2) = (1 2 3)(0 3 2)`, `(0 1 2 3 4) = (2 3 4)(0 1 4)`, `(0 2 4 1 3) = (1 2 4)(0 1 3)`, each
factor conjugate to `(2 3 4)` by the conjugator given. -/
theorem inClassProd_zRead_reps :
    InClassProd zRead zRead 1 ∧ InClassProd zRead zRead gPres ∧
    InClassProd zRead zRead yRead ∧ InClassProd zRead zRead alpha5 ∧
    InClassProd zRead zRead (alpha5 * alpha5) :=
  ⟨inClassProd_of (mk5 c[2, 3, 4]) (mk5 c[2, 4, 3]) 1 (mk5 (c[0, 1] * c[3, 4]))
      (by decide) (by decide) (by decide),
    inClassProd_of (mk5 c[1, 2, 3]) (mk5 c[0, 3, 1]) (mk5 c[0, 4, 1]) (mk5 (c[0, 2] * c[1, 4]))
      (by decide) (by decide) (by decide),
    inClassProd_of (mk5 c[1, 2, 3]) (mk5 c[0, 3, 2]) (mk5 c[0, 4, 1]) (mk5 c[0, 4, 2])
      (by decide) (by decide) (by decide),
    inClassProd_of (mk5 c[2, 3, 4]) (mk5 c[0, 1, 4]) 1 (mk5 (c[0, 2] * c[1, 3]))
      (by decide) (by decide) (by decide),
    inClassProd_of (mk5 c[1, 2, 4]) (mk5 c[0, 1, 3]) (mk5 c[1, 3, 2]) (mk5 (c[0, 4] * c[1, 2]))
      (by decide) (by decide) (by decide)⟩

/-- **The four witnesses of `2A · 3A`**: `(0 1)(2 3) = (1 4)(2 3) · (0 4 1)`,
`(0 1 2) = (0 1)(2 3) · (1 3 2)`, `(0 1 2 3 4) = (1 2)(3 4) · (0 2 4)`,
`(0 2 4 1 3) = (1 3)(2 4) · (0 4 3)`, the first factor conjugate to `(0 1)(2 3)` and the second
to `(2 3 4)`. -/
theorem inClassProd_gPres_reps :
    InClassProd gPres zRead gPres ∧ InClassProd gPres zRead yRead ∧
    InClassProd gPres zRead alpha5 ∧ InClassProd gPres zRead (alpha5 * alpha5) :=
  ⟨inClassProd_of (mk5 (c[1, 4] * c[2, 3])) (mk5 c[0, 4, 1]) (mk5 c[0, 1, 4])
      (mk5 (c[0, 3] * c[1, 2])) (by decide) (by decide) (by decide),
    inClassProd_of gPres (mk5 c[1, 3, 2]) 1 (mk5 c[1, 4, 2]) (by decide) (by decide) (by decide),
    inClassProd_of (mk5 (c[1, 2] * c[3, 4])) (mk5 c[0, 2, 4]) (mk5 c[0, 2, 4]) (mk5 c[0, 3, 2])
      (by decide) (by decide) (by decide),
    inClassProd_of (mk5 (c[1, 3] * c[2, 4])) (mk5 c[0, 4, 3]) (mk5 c[0, 3, 4]) (mk5 c[0, 2, 3])
      (by decide) (by decide) (by decide)⟩

/-- **`3A · 3A = A₅`**: every element of `A₅` is a product of two conjugates of `(2 3 4)`. -/
theorem inClassProd_zRead (z : A5) : InClassProd zRead zRead z := by
  obtain ⟨u, hu⟩ := exists_conj_rep z
  rw [← inClassProd_conj_iff u]
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := inClassProd_zRead_reps
  rcases hu with h | h | h | h | h <;> rwa [h]

/-- The orders: `g₁² = 1`, `a³ = 1`, `g₁ ≠ 1`, `a ≠ 1`. -/
theorem orders_a5 : gPres ^ 2 = 1 ∧ zRead ^ 3 = 1 ∧ gPres ≠ 1 ∧ zRead ≠ 1 := by
  decide

/-- **`2A · 3A = A₅ ∖ {1}`**: the products of a conjugate of `(0 1)(2 3)` by a conjugate of
`(2 3 4)` are exactly the elements `≠ 1`. -/
theorem inClassProd_gPres_iff (z : A5) : InClassProd gPres zRead z ↔ z ≠ 1 := by
  constructor
  · rintro h rfl
    exact not_inClassProd_one orders_a5.1 orders_a5.2.1 orders_a5.2.2.1 h
  · intro hz
    obtain ⟨u, hu⟩ := exists_conj_rep z
    rw [← inClassProd_conj_iff u]
    obtain ⟨h₂, h₃, h₄, h₅⟩ := inClassProd_gPres_reps
    rcases hu with h | h | h | h | h
    · exact absurd (conj_eq_one_iff.mp h) hz
    all_goals rwa [h]

/-- The centraliser of `a = (2 3 4)` in `A₅` is `{1, a, a⁻¹}`. -/
theorem commute_zRead_iff :
    ∀ v : A5, zRead * v = v * zRead ↔ v = 1 ∨ v = zRead ∨ v = zRead⁻¹ := by
  decide +kernel

/-- **The Boolean domain on `A₅`**: `v ∈ C(a)` and `a v` conjugate to `a` iff `v ∈ {1, a}`. -/
theorem domain_a5 (v : A5) : Commute zRead v ∧ IsConj zRead (zRead * v) ↔ v = 1 ∨ v = zRead := by
  constructor
  · rintro ⟨hc, h⟩
    rcases (commute_zRead_iff v).1 hc with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rw [mul_inv_cancel, isConj_one_left] at h
      exact absurd h orders_a5.2.2.2
  · rintro (rfl | rfl)
    · exact ⟨Commute.one_right _, by rw [mul_one]⟩
    · exact ⟨Commute.refl _, isConj_iff.2 ⟨mk5 (c[0, 1] * c[3, 4]), by decide⟩⟩

/-- **The clause product is injective on `{1, a}³`**: the eight values `P(x)` are distinct. -/
theorem clauseProd_inj_a5 : ∀ b₀ b₁ b₂ b₀' b₁' b₂' : Bool,
    enc zRead b₀ * yRead * enc zRead b₁ * yRead * enc zRead b₂ =
      enc zRead b₀' * yRead * enc zRead b₁' * yRead * enc zRead b₂' →
    b₀ = b₀' ∧ b₁ = b₁' ∧ b₂ = b₂' := by
  decide +kernel

/-- The eight values `k = P(x)`, `x ∈ {1, a}³` (`f`, `t` for `1`, `a`): `fff ↦ (0 2 1)`,
`fft ↦ (0 2 3 4 1)`, `ftf ↦ (0 2 1 3 4)`, `ftt ↦ (0 2 4 1 3)`, `tff ↦ (0 3 4 2 1)`,
`tft ↦ (0 3 2 4 1)`, `ttf ↦ (0 3 2 1 4)`, `ttt ↦ (0 3)(1 4)`. -/
theorem clauseProd_values :
    clauseProd yRead ![1, 1, 1] = mk5 c[0, 2, 1] ∧
    clauseProd yRead ![1, 1, zRead] = mk5 c[0, 2, 3, 4, 1] ∧
    clauseProd yRead ![1, zRead, 1] = mk5 c[0, 2, 1, 3, 4] ∧
    clauseProd yRead ![1, zRead, zRead] = mk5 c[0, 2, 4, 1, 3] ∧
    clauseProd yRead ![zRead, 1, 1] = mk5 c[0, 3, 4, 2, 1] ∧
    clauseProd yRead ![zRead, 1, zRead] = mk5 c[0, 3, 2, 4, 1] ∧
    clauseProd yRead ![zRead, zRead, 1] = mk5 c[0, 3, 2, 1, 4] ∧
    clauseProd yRead ![zRead, zRead, zRead] = mk5 (c[0, 3] * c[1, 4]) := by
  decide

end A5

/-! ## Part 3. The guarded clause -/

section Clause

variable {G : Type*} [Group G]

/-- The data of the compilation in a group `G`, with the finite facts that the gadgets need. -/
structure Kit (G : Type*) [Group G] where
  /-- The Boolean letter: `false ↦ 1`, `true ↦ a`. -/
  a : G
  /-- The separating constant of the clause product. -/
  c : G
  /-- The right-hand side of the presence line of an absent clause. -/
  g₀ : G
  /-- The right-hand side of the presence line of a present clause. -/
  g₁ : G
  /-- The first constant of the constant gadget. -/
  e₁ : G
  /-- The second constant of the constant gadget. -/
  e₂ : G
  /-- `cl(g₀) cl(a)` is the whole group. -/
  absent : ∀ z, InClassProd g₀ a z
  /-- `cl(g₁) cl(a)` is the group without `1`. -/
  present : ∀ z, InClassProd g₁ a z ↔ z ≠ 1
  /-- The clause product is injective on `{1, a}³`. -/
  inj : ∀ x y : Fin 3 → Bool,
    clauseProd c (fun r => enc a (x r)) = clauseProd c (fun r => enc a (y r)) → x = y
  /-- The Boolean domain: `v ∈ C(a)` and `a v ∼ a` iff `v ∈ {1, a}`. -/
  domain : ∀ v, Commute a v ∧ IsConj a (a * v) ↔ v = 1 ∨ v = a
  /-- The centralisers of `e₁` and `e₂` meet in `1`. -/
  one : ∀ v, Commute e₁ v ∧ Commute e₂ v ↔ v = 1

namespace Kit

variable (K : Kit G)

/-- `g₁ ≠ g₀`: `1 ∈ cl(g₀) cl(a)` but `1 ∉ cl(g₁) cl(a)`. -/
theorem g₁_ne_g₀ : K.g₁ ≠ K.g₀ := fun h => (K.present 1).1 (by rw [h]; exact K.absent 1) rfl

/-- **The guard on the whole group**: for `w ∈ {g₀, g₁}` and any `x₁, x₂, x₃, k`, the seven
lines are solvable iff `w = g₀` or `k ≠ x₁ c x₂ c x₃`. -/
theorem guardedClause_iff' {k w x₁ x₂ x₃ : G} (hw : w = K.g₀ ∨ w = K.g₁) :
    GuardedClause K.a K.c k w x₁ x₂ x₃ ↔ w = K.g₀ ∨ k ≠ x₁ * K.c * x₂ * K.c * x₃ := by
  rw [ClauseGadget.guardedClause_iff]
  rcases hw with rfl | rfl
  · exact iff_of_true (K.absent _) (Or.inl rfl)
  · rw [K.present, Ne, clauseDefect_eq_one_iff, or_iff_right K.g₁_ne_g₀]

/-- **The guarded clause from the finite facts**: for `x, x' ∈ {0, 1}³`, `k = P(enc x')` and
`w ∈ {g₀, g₁}`, the seven lines on `enc x` are solvable iff `w = g₀` or `x ≠ x'`. -/
theorem guardedClause_iff (x x' : Fin 3 → Bool) {w : G} (hw : w = K.g₀ ∨ w = K.g₁) :
    GuardedClause K.a K.c (clauseProd K.c fun r => enc K.a (x' r)) w
      (enc K.a (x 0)) (enc K.a (x 1)) (enc K.a (x 2)) ↔ w = K.g₀ ∨ x ≠ x' := by
  rw [K.guardedClause_iff' hw]
  exact or_congr_right (not_congr ⟨fun h => K.inj x x' h.symm, fun h => by subst h; rfl⟩)

/-- The guarded clause with the presence bit `β`, `w = g₁` if `β` and `w = g₀` otherwise: the
lines are solvable iff `β → x ≠ x'`. -/
theorem guardedClause_cond_iff (x x' : Fin 3 → Bool) (β : Bool) :
    GuardedClause K.a K.c (clauseProd K.c fun r => enc K.a (x' r)) (cond β K.g₁ K.g₀)
      (enc K.a (x 0)) (enc K.a (x 1)) (enc K.a (x 2)) ↔ (β = true → x ≠ x') := by
  cases β
  · exact iff_of_true ((K.guardedClause_iff x x' (Or.inl rfl)).2 (Or.inl rfl))
      fun h => absurd h Bool.false_ne_true
  · rw [Bool.cond_true, K.guardedClause_iff x x' (Or.inr rfl), or_iff_right K.g₁_ne_g₀]
    exact ⟨fun h _ => h, fun h => h rfl⟩

/-- The domain gadget with `E = 1` cuts out `{1, a}`. -/
theorem domGadget_iff (v : G) : DomGadget K.a 1 v ↔ v = 1 ∨ v = K.a := by
  rw [ClauseGadget.domGadget_iff, inv_one, mul_one]
  exact K.domain v

/-- The constant gadget: the two centraliser gadgets of `e₁`, `e₂` force `1`. -/
theorem oneGadget_iff (v : G) : CentGadget K.e₁ v ∧ CentGadget K.e₂ v ↔ v = 1 := by
  rw [centGadget_iff, centGadget_iff]
  exact K.one v

end Kit

/-- The compilation data on `A₅` in Lean's convention: `a = (2 3 4)`, `c = (0 1 2)`,
`g₀ = (2 3 4)`, `g₁ = (0 1)(2 3)`, `e₁ = (0 1 2)`, `e₂ = (0 1 2 3 4)`. -/
def kitA5 : Kit A5 where
  a := zRead
  c := yRead
  g₀ := zRead
  g₁ := gPres
  e₁ := yRead
  e₂ := alpha5
  absent := inClassProd_zRead
  present := inClassProd_gPres_iff
  inj x y h := by
    obtain ⟨h₀, h₁, h₂⟩ := clauseProd_inj_a5 _ _ _ _ _ _ h
    exact fin3_ext h₀ h₁ h₂
  domain := domain_a5
  one := commute_yRead_alpha5_iff

/-- **The guard on `A₅`**: for `w ∈ {(2 3 4), (0 1)(2 3)}` and any `x₁, x₂, x₃, k ∈ A₅`, the
seven lines are solvable iff `w = (2 3 4)` or `k ≠ x₁ c x₂ c x₃`. -/
theorem guardedClause_a5' {k w x₁ x₂ x₃ : A5} (hw : w = zRead ∨ w = gPres) :
    GuardedClause zRead yRead k w x₁ x₂ x₃ ↔ w = zRead ∨ k ≠ x₁ * yRead * x₂ * yRead * x₃ :=
  kitA5.guardedClause_iff' hw

/-- **The guarded clause on `A₅`**: for `x, x* ∈ {1, a}³` (`enc x`, `enc x*`), `k = P(x*)` and
`w ∈ {g₀, g₁}`, the seven lines have a solution in the auxiliaries iff `w = g₀ ∨ x ≠ x*`. -/
theorem guardedClause_a5 (x x' : Fin 3 → Bool) {w : A5} (hw : w = zRead ∨ w = gPres) :
    GuardedClause zRead yRead (clauseProd yRead fun r => enc zRead (x' r)) w
      (enc zRead (x 0)) (enc zRead (x 1)) (enc zRead (x 2)) ↔ w = zRead ∨ x ≠ x' :=
  kitA5.guardedClause_iff x x' hw

/-- **The unit clause** `X ≠ β`: the guarded clause with `x₁ = x₂ = x₃ = enc β'` and
`k = P(enc β, enc β, enc β)` is solvable iff `w = g₀ ∨ β' ≠ β`. -/
theorem guardedClause_unit_a5 (β β' : Bool) {w : A5} (hw : w = zRead ∨ w = gPres) :
    GuardedClause zRead yRead (clauseProd yRead fun _ => enc zRead β) w
      (enc zRead β') (enc zRead β') (enc zRead β') ↔ w = zRead ∨ β' ≠ β :=
  (guardedClause_a5 (fun _ => β') (fun _ => β) hw).trans
    (or_congr_right (not_congr ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩))

end Clause

/-! ## Part 4. The opposite convention -/

section Opposite

variable {G : Type*} [Group G]

/-- The encoding commutes with `op`. -/
theorem enc_op (a : G) (b : Bool) : enc (op a) b = op (enc a b) := by
  cases b <;> rfl

/-- In the opposite group the clause product is reversed: `P(op x) = op (x₂ c x₁ c x₀)`. -/
theorem clauseProd_op (c : G) (x : Fin 3 → G) :
    clauseProd (op c) (fun r => op (x r)) = op (x 2 * c * x 1 * c * x 0) := by
  apply unop_injective
  simp only [clauseProd, unop_mul, unop_op, mul_assoc]

/-- The compilation data on `A₅ᵐᵒᵖ`, the opposite convention: the same elements. -/
def kitA5op : Kit A5ᵐᵒᵖ where
  a := op zRead
  c := op yRead
  g₀ := op zRead
  g₁ := op gPres
  e₁ := op yRead
  e₂ := op alpha5
  absent _ := inClassProd_op.2 (inClassProd_zRead _)
  present z := by rw [inClassProd_op, inClassProd_gPres_iff, Ne, Ne, unop_eq_one_iff]
  inj x y h := by
    simp only [enc_op, clauseProd_op, op_inj] at h
    obtain ⟨h₂, h₁, h₀⟩ := clauseProd_inj_a5 _ _ _ _ _ _ h
    exact fin3_ext h₀ h₁ h₂
  domain v := by rw [← op_unop v, domainCond_op, domain_a5, op_eq_one_iff, op_inj]
  one v := by
    rw [← op_unop v, commute_op, commute_op, op_eq_one_iff]
    exact commute_yRead_alpha5_iff (unop v)

/-- **The guarded clause in the opposite convention**: the same lines over `A₅ᵐᵒᵖ`, with
`k = x*₃ c x*₂ c x*₁` (computed in Lean's convention), are solvable iff `w = g₀ ∨ x ≠ x*`. -/
theorem guardedClause_op (x x' : Fin 3 → Bool) {w : A5} (hw : w = zRead ∨ w = gPres) :
    GuardedClause (op zRead) (op yRead)
        (op (enc zRead (x' 2) * yRead * enc zRead (x' 1) * yRead * enc zRead (x' 0))) (op w)
        (op (enc zRead (x 0))) (op (enc zRead (x 1))) (op (enc zRead (x 2))) ↔
      w = zRead ∨ x ≠ x' := by
  have h := kitA5op.guardedClause_iff x x' (w := op w)
    (by rcases hw with rfl | rfl; exacts [Or.inl rfl, Or.inr rfl])
  simp only [kitA5op, enc_op, clauseProd_op, op_inj] at h
  exact h

end Opposite

/-! ## Part 5. The six-line Boolean domain -/

section Domain

/-- **The six-line domain on `A₅`**: with `E = 1`, the gadget cuts out `{1, (2 3 4)}`. -/
theorem domGadget_a5 (v : A5) : DomGadget zRead 1 v ↔ v = 1 ∨ v = zRead :=
  kitA5.domGadget_iff v

/-- **The six-line domain is convention-free**: over `A₅ᵐᵒᵖ` it cuts out the same set. -/
theorem domGadget_op_a5 (v : A5) : DomGadget (op zRead) 1 (op v) ↔ v = 1 ∨ v = zRead := by
  rw [domGadget_iff, inv_one, mul_one, domainCond_op]
  exact domain_a5 v

end Domain

/-! ## Part 6. Composition and the host `H_N` -/

section Systems

variable {G V W : Type*} [Group G]

/-- The line `e` with its variables renamed along `f`. -/
def renameEqn (f : V → W) (e : Eqn V G) : Eqn W G := ⟨fun r => f (e.scope r), e.target⟩

/-- A renamed line holds iff the line holds on the composite assignment. -/
theorem holds_renameEqn (f : V → W) (e : Eqn V G) (s : W → G) :
    (renameEqn f e).Holds s ↔ e.Holds (s ∘ f) :=
  Iff.rfl

/-- The projection of a gadget `S` on its main variables `V`: the assignments `x` of `V` that
extend, along the auxiliaries `A`, to a solution of `S`. -/
def Proj {A ι : Type*} (S : ι → Eqn (V ⊕ A) G) (x : V → G) : Prop :=
  ∃ t : A → G, Solves S (Sum.elim x t)

/-- The gadget `S` with its main variables renamed along `f : W → V`. -/
def renameMain {A ι : Type*} (f : W → V) (S : ι → Eqn (W ⊕ A) G) : ι → Eqn (V ⊕ A) G :=
  fun i => renameEqn (Sum.map f id) (S i)

/-- Renaming the main variables composes the projection with the renaming. -/
theorem proj_renameMain {A ι : Type*} (f : W → V) (S : ι → Eqn (W ⊕ A) G) (x : V → G) :
    Proj (renameMain f S) x ↔ Proj S (x ∘ f) := by
  refine exists_congr fun t => forall_congr' fun i => ?_
  change (S i).Holds (Sum.elim x t ∘ Sum.map f id) ↔ _
  rw [Sum.elim_comp_map, Function.comp_id]

/-- The union of the gadgets `S j`, `j : J`, which share the main variables `V` and have
pairwise disjoint auxiliaries: the auxiliaries of `S j` become `⟨j, ·⟩`. -/
def sysUnion {J : Type*} {A ι : J → Type*} (S : ∀ j, ι j → Eqn (V ⊕ A j) G) :
    (Σ j, ι j) → Eqn (V ⊕ Σ j, A j) G :=
  fun i => renameEqn (Sum.map id (Sigma.mk i.1)) (S i.1 i.2)

/-- **Composition**: the projection of a union of gadgets with disjoint auxiliaries is the
intersection of their projections. -/
theorem proj_sysUnion {J : Type*} {A ι : J → Type*} (S : ∀ j, ι j → Eqn (V ⊕ A j) G)
    (x : V → G) : Proj (sysUnion S) x ↔ ∀ j, Proj (S j) x := by
  constructor
  · rintro ⟨t, ht⟩ j
    refine ⟨fun a => t ⟨j, a⟩, fun i => ?_⟩
    have h : (S j i).Holds (Sum.elim x t ∘ Sum.map id (Sigma.mk j)) := ht ⟨j, i⟩
    rwa [Sum.elim_comp_map, Function.comp_id] at h
  · intro h
    choose t ht using h
    refine ⟨fun a => t a.1 a.2, fun i => ?_⟩
    change (S i.1 i.2).Holds (Sum.elim x _ ∘ Sum.map id (Sigma.mk i.1))
    rw [Sum.elim_comp_map, Function.comp_id]
    exact ht i.1 i.2

/-- The union of two gadgets with disjoint auxiliaries `A` and `B`. -/
def sysAppend {A B ι κ : Type*} (S : ι → Eqn (V ⊕ A) G) (T : κ → Eqn (V ⊕ B) G) :
    ι ⊕ κ → Eqn (V ⊕ (A ⊕ B)) G :=
  Sum.elim (fun i => renameEqn (Sum.map id Sum.inl) (S i))
    (fun j => renameEqn (Sum.map id Sum.inr) (T j))

/-- **Composition of two gadgets**: the projection of the union is the intersection. -/
theorem proj_sysAppend {A B ι κ : Type*} (S : ι → Eqn (V ⊕ A) G) (T : κ → Eqn (V ⊕ B) G)
    (x : V → G) : Proj (sysAppend S T) x ↔ Proj S x ∧ Proj T x := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨⟨t ∘ Sum.inl, fun i => ?_⟩, ⟨t ∘ Sum.inr, fun j => ?_⟩⟩
    · have h : (S i).Holds (Sum.elim x t ∘ Sum.map id Sum.inl) := ht (.inl i)
      rwa [Sum.elim_comp_map, Function.comp_id] at h
    · have h : (T j).Holds (Sum.elim x t ∘ Sum.map id Sum.inr) := ht (.inr j)
      rwa [Sum.elim_comp_map, Function.comp_id] at h
  · rintro ⟨⟨t₁, h₁⟩, ⟨t₂, h₂⟩⟩
    refine ⟨Sum.elim t₁ t₂, ?_⟩
    rintro (i | j)
    · change (S i).Holds (Sum.elim x (Sum.elim t₁ t₂) ∘ Sum.map id Sum.inl)
      rw [Sum.elim_comp_map, Function.comp_id, Sum.elim_comp_inl]
      exact h₁ i
    · change (T j).Holds (Sum.elim x (Sum.elim t₁ t₂) ∘ Sum.map id Sum.inr)
      rw [Sum.elim_comp_map, Function.comp_id, Sum.elim_comp_inr]
      exact h₂ j

/-- The centraliser gadget as a system: main variable `v` (the point of `Unit`), auxiliaries
`v', y₁, w₁, y₂, w₂` (`0, …, 4`), and the four lines of `CentLines`. -/
def centSys (g : G) : Fin 4 → Eqn (Unit ⊕ Fin 5) G :=
  ![⟨![.inl (), .inr 1, .inr 2], 1⟩, ⟨![.inr 0, .inr 1, .inr 2], g⟩,
    ⟨![.inr 3, .inr 4, .inl ()], 1⟩, ⟨![.inr 3, .inr 4, .inr 0], g⟩]

/-- The projection of `centSys g` is `CentGadget g`. -/
theorem proj_centSys (g : G) (x : Unit → G) : Proj (centSys g) x ↔ CentGadget g (x ()) := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t 0, t 1, t 2, t 3, t 4, ht 0, ht 1, ht 2, ht 3⟩
  · rintro ⟨v', y₁, w₁, y₂, w₂, h₁, h₂, h₃, h₄⟩
    refine ⟨![v', y₁, w₁, y₂, w₂], fun i => ?_⟩
    fin_cases i
    exacts [h₁, h₂, h₃, h₄]

/-- The domain gadget as a system: main variables `v` (`0`) and `E` (`1`), auxiliaries
`v', y₁, w₁, y₂, w₂, p, q` (`0, …, 6`), and the six lines of `DomLines`. -/
def domSys (a : G) : Fin 6 → Eqn (Fin 2 ⊕ Fin 7) G :=
  ![⟨![.inl 0, .inr 1, .inr 2], 1⟩, ⟨![.inr 0, .inr 1, .inr 2], a⟩,
    ⟨![.inr 3, .inr 4, .inl 0], 1⟩, ⟨![.inr 3, .inr 4, .inr 0], a⟩,
    ⟨![.inr 5, .inl 1, .inr 6], 1⟩, ⟨![.inr 5, .inr 0, .inr 6], a⟩]

/-- The projection of `domSys a` is `DomGadget a`. -/
theorem proj_domSys (a : G) (x : Fin 2 → G) : Proj (domSys a) x ↔ DomGadget a (x 1) (x 0) := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t 0, t 1, t 2, t 3, t 4, t 5, t 6, ⟨ht 0, ht 1, ht 2, ht 3⟩, ht 4, ht 5⟩
  · rintro ⟨v', y₁, w₁, y₂, w₂, p, q, ⟨h₁, h₂, h₃, h₄⟩, h₅, h₆⟩
    refine ⟨![v', y₁, w₁, y₂, w₂, p, q], fun i => ?_⟩
    fin_cases i
    exacts [h₁, h₂, h₃, h₄, h₅, h₆]

/-- The guarded clause as a system: main variables `x₁, x₂, x₃` (`0, 1, 2`), auxiliaries
`p₁, q₁, y₂, s, p₂, q₂, B, p₃, q₃` (`0, …, 8`), and the seven lines of `ClauseLines`. -/
def clauseSys (a c k w : G) : Fin 7 → Eqn (Fin 3 ⊕ Fin 9) G :=
  ![⟨![.inr 0, .inr 1, .inl 1], c⁻¹⟩, ⟨![.inr 2, .inr 0, .inr 1], c⟩,
    ⟨![.inl 0, .inr 2, .inr 3], k⟩, ⟨![.inr 4, .inl 2, .inr 5], 1⟩,
    ⟨![.inr 4, .inr 6, .inr 5], a⟩, ⟨![.inr 7, .inr 6, .inr 8], 1⟩,
    ⟨![.inr 7, .inr 3, .inr 8], w⟩]

/-- The projection of `clauseSys a c k w` is `GuardedClause a c k w`. -/
theorem proj_clauseSys (a c k w : G) (x : Fin 3 → G) :
    Proj (clauseSys a c k w) x ↔ GuardedClause a c k w (x 0) (x 1) (x 2) := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t 0, t 1, t 2, t 3, t 4, t 5, t 6, t 7, t 8, ht 0, ht 1, ht 2, ht 3, ht 4, ht 5, ht 6⟩
  · rintro ⟨p₁, q₁, y₂, s, p₂, q₂, B, p₃, q₃, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    refine ⟨![p₁, q₁, y₂, s, p₂, q₂, B, p₃, q₃], fun i => ?_⟩
    fin_cases i
    exacts [h₁, h₂, h₃, h₄, h₅, h₆, h₇]

/-- **The guarded clause as a system on `A₅`**: the assignment `enc x` of the main variables of
`clauseSys` with `k = P(enc x*)` extends to a solution iff `w = g₀ ∨ x ≠ x*`. -/
theorem proj_clauseSys_a5 (x x' : Fin 3 → Bool) {w : A5} (hw : w = zRead ∨ w = gPres) :
    Proj (clauseSys zRead yRead (clauseProd yRead fun r => enc zRead (x' r)) w)
        (fun r => enc zRead (x r)) ↔ w = zRead ∨ x ≠ x' :=
  (proj_clauseSys _ _ _ _ _).trans (guardedClause_a5 x x' hw)

end Systems

section Host

variable {G : Type*} [Group G]

/-- A clause slot on `N` variables: the indices `(i₀, i₁, i₂)` of its variables and the
assignment `(β₀, β₁, β₂)` that falsifies it. The unit clause `X_i ≠ β` is `((i, i, i), (β, β, β))`.
-/
abbrev Clause (N : ℕ) := (Fin 3 → Fin N) × (Fin 3 → Bool)

/-- `b` satisfies the clause `C`: `(b(i₀), b(i₁), b(i₂))` is not the falsifying assignment. -/
def ClauseSat {N : ℕ} (C : Clause N) (b : Fin N → Bool) : Prop := (fun r => b (C.1 r)) ≠ C.2

/-- `b` satisfies the formula given by the slots `cl` and the presence bits `u`: every present
clause is satisfied. -/
def FormulaSat {N : ℕ} {κ : Type*} (cl : κ → Clause N) (u : κ → Bool) (b : Fin N → Bool) :
    Prop :=
  ∀ k, u k = true → ClauseSat (cl k) b

/-- The lines of the host: the eight lines of the constant gadget, six lines for each
variable, seven lines for each slot. -/
abbrev HostLine (N : ℕ) (κ : Type*) := (Fin 4 ⊕ Fin 4) ⊕ ((Σ _ : Fin N, Fin 6) ⊕ (Σ _ : κ, Fin 7))

/-- The variables of the host: `E` (`none`) and `X_i` (`some i`), then the auxiliaries: ten for
the constant gadget, seven for each variable, nine for each slot. -/
abbrev HostVar (N : ℕ) (κ : Type*) :=
  Option (Fin N) ⊕ ((Fin 5 ⊕ Fin 5) ⊕ ((Σ _ : Fin N, Fin 7) ⊕ (Σ _ : κ, Fin 9)))

/-- **The composed host `H_N`**: the constant gadget on `E`, the domain gadget on each `(X_i, E)`,
and for each slot `k` the guarded clause on `(X_{i₀}, X_{i₁}, X_{i₂})` with `k = P(enc β)`; the
presence bit `u k` is carried by the right-hand side `w = g₁` (present) or `g₀` (absent) of its
presence line. All the other right-hand sides depend on the slots only. -/
def hostSys (K : Kit G) {N : ℕ} {κ : Type*} (cl : κ → Clause N) (u : κ → Bool) :
    HostLine N κ → Eqn (HostVar N κ) G :=
  sysAppend
    (renameMain (fun _ : Unit => none) (sysAppend (centSys K.e₁) (centSys K.e₂)))
    (sysAppend
      (sysUnion fun i : Fin N => renameMain ![some i, none] (domSys K.a))
      (sysUnion fun k : κ => renameMain (fun r => some ((cl k).1 r))
        (clauseSys K.a K.c (clauseProd K.c fun r => enc K.a ((cl k).2 r))
          (cond (u k) K.g₁ K.g₀))))

/-- The projection of the host on `(E, X)`: `E = 1` and `X` is the encoding of an assignment
satisfying the formula. -/
theorem proj_hostSys (K : Kit G) {N : ℕ} {κ : Type*} (cl : κ → Clause N) (u : κ → Bool)
    (x : Option (Fin N) → G) :
    Proj (hostSys K cl u) x ↔
      x none = 1 ∧ ∃ b : Fin N → Bool, FormulaSat cl u b ∧ ∀ i, x (some i) = enc K.a (b i) := by
  simp only [hostSys, proj_sysAppend, proj_renameMain, proj_sysUnion, proj_centSys,
    proj_domSys, proj_clauseSys, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [K.oneGadget_iff]
  constructor
  · rintro ⟨hE, hD, hC⟩
    have hX : ∀ i, ∃ β : Bool, x (some i) = enc K.a β := fun i => by
      have h := hD i
      rw [hE, K.domGadget_iff] at h
      rcases h with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    choose b hb using hX
    refine ⟨hE, b, fun k => ?_, hb⟩
    have h := hC k
    simp only [hb] at h
    exact (K.guardedClause_cond_iff (fun r => b ((cl k).1 r)) (cl k).2 (u k)).1 h
  · rintro ⟨hE, b, hb, hx⟩
    refine ⟨hE, fun i => ?_, fun k => ?_⟩
    · rw [hE, K.domGadget_iff, hx]
      cases b i
      exacts [Or.inl rfl, Or.inr rfl]
    · simp only [hx]
      exact (K.guardedClause_cond_iff (fun r => b ((cl k).1 r)) (cl k).2 (u k)).2 (hb k)

/-- **The host compiles the formula**: the solutions of `H_N`, projected on `(X_i)`, are exactly
the encodings `0 ↦ 1`, `1 ↦ a` of the satisfying assignments. -/
theorem hostSys_iff (K : Kit G) {N : ℕ} {κ : Type*} (cl : κ → Clause N) (u : κ → Bool)
    (X : Fin N → G) :
    (∃ s, Solves (hostSys K cl u) s ∧ ∀ i, s (.inl (some i)) = X i) ↔
      ∃ b : Fin N → Bool, FormulaSat cl u b ∧ ∀ i, X i = enc K.a (b i) := by
  constructor
  · rintro ⟨s, hs, hX⟩
    have hp : Proj (hostSys K cl u) (s ∘ Sum.inl) :=
      ⟨s ∘ Sum.inr, by rwa [Sum.elim_comp_inl_inr]⟩
    obtain ⟨-, b, hb, hx⟩ := (proj_hostSys K cl u _).1 hp
    exact ⟨b, hb, fun i => (hX i).symm.trans (hx i)⟩
  · rintro ⟨b, hb, hX⟩
    obtain ⟨t, ht⟩ := (proj_hostSys K cl u fun o => o.elim 1 X).2 ⟨rfl, b, hb, hX⟩
    exact ⟨Sum.elim _ t, ht, fun i => rfl⟩

/-- The same, as an equality of sets. -/
theorem image_hostSys (K : Kit G) {N : ℕ} {κ : Type*} (cl : κ → Clause N) (u : κ → Bool) :
    (fun (s : HostVar N κ → G) (i : Fin N) => s (.inl (some i))) ''
        {s | Solves (hostSys K cl u) s} =
      (fun (b : Fin N → Bool) i => enc K.a (b i)) '' {b | FormulaSat cl u b} := by
  ext X
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨b, hb, hX⟩ := (hostSys_iff K cl u _).1 ⟨s, hs, fun i => rfl⟩
    exact ⟨b, hb, (funext hX).symm⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨s, hs, hX⟩ := (hostSys_iff K cl u _).2 ⟨b, hb, fun i => rfl⟩
    exact ⟨s, hs, funext hX⟩

/-- The host has `7 |κ| + 6 N + 8` lines. -/
theorem card_hostLine (N : ℕ) (κ : Type*) [Fintype κ] :
    Fintype.card (HostLine N κ) = 7 * Fintype.card κ + 6 * N + 8 := by
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  ring

/-- The host has `9 |κ| + 8 N + 11` variables. -/
theorem card_hostVar (N : ℕ) (κ : Type*) [Fintype κ] :
    Fintype.card (HostVar N κ) = 9 * Fintype.card κ + 8 * N + 11 := by
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fintype.card_option,
    Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

/-- **The host `H_N` on `A₅`**, Lean's convention. -/
theorem hostA5_iff {N : ℕ} {κ : Type*} (cl : κ → Clause N) (u : κ → Bool) (X : Fin N → A5) :
    (∃ s, Solves (hostSys kitA5 cl u) s ∧ ∀ i, s (.inl (some i)) = X i) ↔
      ∃ b : Fin N → Bool, FormulaSat cl u b ∧ ∀ i, X i = enc zRead (b i) :=
  hostSys_iff kitA5 cl u X

/-- **The host `H_N` on `A₅ᵐᵒᵖ`**, the opposite convention. -/
theorem hostA5op_iff {N : ℕ} {κ : Type*} (cl : κ → Clause N) (u : κ → Bool)
    (X : Fin N → A5ᵐᵒᵖ) :
    (∃ s, Solves (hostSys kitA5op cl u) s ∧ ∀ i, s (.inl (some i)) = X i) ↔
      ∃ b : Fin N → Bool, FormulaSat cl u b ∧ ∀ i, X i = op (enc zRead (b i)) := by
  rw [hostSys_iff]
  simp only [kitA5op, enc_op]

/-- **The full host on `A₅`**: one guarded clause for each slot of `Fin N³ × {0, 1}³`; for every
set `φ` of present slots, the projection on `(X_i)` is the set of satisfying assignments. -/
theorem fullHostA5_iff {N : ℕ} (φ : Clause N → Bool) (X : Fin N → A5) :
    (∃ s, Solves (hostSys kitA5 id φ) s ∧ ∀ i, s (.inl (some i)) = X i) ↔
      ∃ b : Fin N → Bool, (∀ C, φ C = true → ClauseSat C b) ∧ ∀ i, X i = enc zRead (b i) :=
  hostA5_iff id φ X

/-- The slots of the host of the text: the eight falsifying patterns on each triple
`i₀ < i₁ < i₂` of variables, and the two unit clauses on each variable. -/
abbrev TextSlot (N : ℕ) := ({t : Fin 3 → Fin N // StrictMono t} × (Fin 3 → Bool)) ⊕ (Fin N × Bool)

/-- The clause of a slot of the host of the text. -/
def textClause {N : ℕ} : TextSlot N → Clause N
  | .inl (t, β) => (t.1, β)
  | .inr (i, β) => (fun _ => i, fun _ => β)

/-- **The host of the text on `A₅`**: `8 C(N, 3) + 2N` guarded clauses; for every set of present
clauses, the projection on `(X_i)` is the set of satisfying assignments. -/
theorem textHostA5_iff {N : ℕ} (u : TextSlot N → Bool) (X : Fin N → A5) :
    (∃ s, Solves (hostSys kitA5 textClause u) s ∧ ∀ i, s (.inl (some i)) = X i) ↔
      ∃ b : Fin N → Bool, FormulaSat textClause u b ∧ ∀ i, X i = enc zRead (b i) :=
  hostA5_iff textClause u X

/-- A unit slot `((i, i, i), (β, β, β))` is satisfied iff `b i ≠ β`. -/
theorem clauseSat_unit {N : ℕ} (i : Fin N) (β : Bool) (b : Fin N → Bool) :
    ClauseSat ((fun _ => i, fun _ => β) : Clause N) b ↔ b i ≠ β :=
  not_congr ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩

end Host

end ClauseGadget
